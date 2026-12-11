// SPDX-License-Identifier: BSD-3-Clause
// Time Bitcoin Core v30.0 input-script verification on confirmed spends.
#include <policy/policy.h>
#include <primitives/transaction.h>
#include <script/interpreter.h>
#include <script/script_error.h>
#include <streams.h>

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <span>
#include <string>
#include <vector>

namespace {
using Clock = std::chrono::steady_clock;
using Stack = std::vector<std::vector<unsigned char>>;

class SimulatedSchnorrChecker : public BaseSignatureChecker
{
public:
    bool CheckSchnorrSignature(std::span<const unsigned char> sig,
                               std::span<const unsigned char> pubkey,
                               SigVersion, ScriptExecutionData&,
                               ScriptError*) const override
    {
        return sig.size() == 65 && pubkey.size() == 32;
    }
};

struct GroupedInput {
    CScript script;
    Stack arguments;
};

CTransaction ReadTransaction(const char* path)
{
    std::ifstream file{path, std::ios::binary};
    if (!file) {
        std::cerr << "Cannot open " << path << '\n';
        std::exit(EXIT_FAILURE);
    }
    const std::vector<unsigned char> bytes{
        std::istreambuf_iterator<char>{file}, std::istreambuf_iterator<char>{}};
    SpanReader reader{std::span<const unsigned char>{bytes}};
    CTransaction tx{deserialize, TX_WITH_WITNESS, reader};
    if (!reader.empty()) {
        std::cerr << "Trailing bytes in " << path << '\n';
        std::exit(EXIT_FAILURE);
    }
    return tx;
}

const CTxOut& SpentOutput(const COutPoint& outpoint,
                          const std::vector<const CTransaction*>& parents)
{
    for (const CTransaction* parent : parents) {
        if (parent->GetHash() == outpoint.hash && outpoint.n < parent->vout.size()) {
            return parent->vout[outpoint.n];
        }
    }
    std::cerr << "Missing spent output\n";
    std::exit(EXIT_FAILURE);
}

void VerifyInputs(const CTransaction& tx, const std::vector<CTxOut>& spent)
{
    PrecomputedTransactionData txdata;
    txdata.Init(tx, std::vector<CTxOut>{spent});
    for (unsigned int index = 0; index < tx.vin.size(); ++index) {
        const CTxIn& input = tx.vin[index];
        ScriptError error{SCRIPT_ERR_UNKNOWN_ERROR};
        const bool valid = VerifyScript(
            input.scriptSig, spent[index].scriptPubKey, &input.scriptWitness,
            STANDARD_SCRIPT_VERIFY_FLAGS,
            TransactionSignatureChecker{&tx, index, spent[index].nValue,
                                        txdata, MissingDataBehavior::ASSERT_FAIL},
            &error);
        if (!valid || error != SCRIPT_ERR_OK) {
            std::cerr << "Input " << index << " failed: "
                      << ScriptErrorString(error) << '\n';
            std::exit(EXIT_FAILURE);
        }
    }
}

void Measure(const char* name, const CTransaction& tx,
             const std::vector<const CTransaction*>& parents)
{
    std::vector<CTxOut> spent;
    spent.reserve(tx.vin.size());
    for (const CTxIn& input : tx.vin) {
        spent.push_back(SpentOutput(input.prevout, parents));
    }
    VerifyInputs(tx, spent);
    std::vector<double> samples;
    samples.reserve(31);
    for (int pass = 0; pass < 31; ++pass) {
        const auto start = Clock::now();
        VerifyInputs(tx, spent);
        const auto elapsed = Clock::now() - start;
        samples.push_back(
            std::chrono::duration<double, std::milli>{elapsed}.count());
    }
    std::sort(samples.begin(), samples.end());
    std::cout << name << " inputs=" << tx.vin.size()
              << " script_verify_ms=" << samples[samples.size() / 2] << '\n';
}

GroupedInput Group(const CTransaction& tx, const std::vector<size_t>& indexes)
{
    const auto& first = tx.vin[indexes.front()].scriptWitness.stack;
    const auto& first_script = first[first.size() - 2];
    assert(first_script.size() >= 34);
    GroupedInput group;
    group.script.insert(group.script.end(), first_script.begin(),
                        first_script.begin() + 34);
    for (size_t part = 0; part < indexes.size(); ++part) {
        const auto& witness = tx.vin[indexes[part]].scriptWitness.stack;
        const auto& script = witness[witness.size() - 2];
        assert(script.size() >= 34);
        assert(std::equal(script.begin(), script.begin() + 34,
                          first_script.begin()));
        if (part != 0) group.script << OP_DROP;
        group.script.insert(group.script.end(), script.begin() + 34,
                            script.end());
    }
    for (auto index = indexes.rbegin(); index != indexes.rend(); ++index) {
        const auto& witness = tx.vin[*index].scriptWitness.stack;
        group.arguments.insert(group.arguments.end(), witness.begin(),
                               witness.end() - 3);
    }
    group.arguments.push_back(first[first.size() - 3]);
    return group;
}

void MeasureGroupedAssert(const CTransaction& tx)
{
    assert(tx.vin.size() == 378);
    std::vector<GroupedInput> groups;
    groups.reserve(30);
    for (size_t g = 0; g < 3; ++g) {
        std::vector<size_t> indexes;
        for (size_t i = 0; i < 5; ++i) indexes.push_back(5 * g + i);
        for (size_t i = 0; i < 4; ++i) indexes.push_back(15 + 4 * g + i);
        groups.push_back(Group(tx, indexes));
    }
    for (size_t start = 27; start < tx.vin.size(); start += 13) {
        std::vector<size_t> indexes;
        for (size_t i = start; i < start + 13; ++i) indexes.push_back(i);
        groups.push_back(Group(tx, indexes));
    }
    assert(groups.size() == 30);
    const SimulatedSchnorrChecker checker;
    const auto execute = [&] {
        for (const auto& group : groups) {
            Stack stack{group.arguments};
            ScriptExecutionData execdata;
            execdata.m_validation_weight_left_init = true;
            execdata.m_validation_weight_left = 1'000'000;
            ScriptError error{SCRIPT_ERR_UNKNOWN_ERROR};
            const bool valid = EvalScript(stack, group.script,
                                          STANDARD_SCRIPT_VERIFY_FLAGS,
                                          checker, SigVersion::TAPSCRIPT,
                                          execdata, &error);
            if (!valid || stack != Stack{{1}}) {
                std::cerr << "Grouped Assert failed: "
                          << ScriptErrorString(error) << '\n';
                std::exit(EXIT_FAILURE);
            }
        }
    };
    execute();
    std::vector<double> samples;
    samples.reserve(31);
    for (int pass = 0; pass < 31; ++pass) {
        const auto start = Clock::now();
        execute();
        const auto elapsed = Clock::now() - start;
        samples.push_back(
            std::chrono::duration<double, std::milli>{elapsed}.count());
    }
    std::sort(samples.begin(), samples.end());
    std::cout << "Grouped Assert inputs=" << groups.size()
              << " core_execute_ms=" << samples[samples.size() / 2]
              << " signature_check=stubbed\n";
}
} // namespace

int main(int argc, char** argv)
{
    if (argc != 7) {
        std::cerr << "Usage: mainnet-validation claim-parent.raw claim.raw "
                     "challenge-parent.raw challenge.raw assert.raw "
                     "disprove.raw\n";
        return EXIT_FAILURE;
    }
    const CTransaction claim_parent = ReadTransaction(argv[1]);
    const CTransaction claim = ReadTransaction(argv[2]);
    const CTransaction challenge_parent = ReadTransaction(argv[3]);
    const CTransaction challenge = ReadTransaction(argv[4]);
    const CTransaction assert_tx = ReadTransaction(argv[5]);
    const CTransaction disprove = ReadTransaction(argv[6]);
    Measure("Claim", claim, {&claim_parent});
    Measure("Challenge", challenge, {&claim, &challenge_parent});
    Measure("Assert", assert_tx, {&claim});
    Measure("Disprove", disprove, {&assert_tx});
    MeasureGroupedAssert(assert_tx);
}
