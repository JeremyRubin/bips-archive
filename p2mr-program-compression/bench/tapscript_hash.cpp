// SPDX-License-Identifier: BSD-3-Clause
#include <crypto/sha256.h>
#include <script/interpreter.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
constexpr int GROUPS = 100'000;
constexpr std::size_t SAMPLES = 31;
using Clock = std::chrono::steady_clock;

struct Sample {
    const char* name;
    opcodetype opcode;
    std::size_t initial_items{1};
    CScript script{};
    std::array<double, SAMPLES> timings{};
};

CScript MakeScript(opcodetype opcode, std::size_t initial_items)
{
    CScript group;
    if (opcode == OP_NOP) {
        group << OP_NOP << OP_NOP << OP_NOP;
    } else if (opcode == OP_ROLL) {
        group << OP_DEPTH << OP_1SUB << OP_ROLL;
    } else {
        group << OP_DUP << opcode << OP_DROP;
    }

    CScript script;
    for (int n = 0; n < GROUPS; ++n) {
        script.insert(script.end(), group.begin(), group.end());
    }
    for (std::size_t remaining = initial_items; remaining >= 2; remaining -= 2) {
        script << OP_2DROP;
    }
    if (initial_items % 2 != 0) {
        script << OP_DROP;
    }
    script << OP_TRUE;
    return script;
}

double Measure(const CScript& script, std::size_t initial_items = 1)
{
    std::vector<std::vector<unsigned char>> stack(
        initial_items, std::vector<unsigned char>(MAX_SCRIPT_ELEMENT_SIZE, 0x42));
    ScriptError error;
    const auto start = Clock::now();
    const bool success = EvalScript(stack, script, SCRIPT_VERIFY_NONE,
                                    BaseSignatureChecker{}, SigVersion::TAPSCRIPT, &error);
    const auto elapsed = Clock::now() - start;
    if (!success || stack != std::vector<std::vector<unsigned char>>{{1}}) {
        std::cerr << "Unexpected script result (" << error << ")\n";
        std::exit(EXIT_FAILURE);
    }
    return std::chrono::duration<double, std::nano>(elapsed).count();
}

void MeasureSerialRipemd160()
{
    constexpr int passes = 213;
    constexpr int hashes_per_group = 3;
    // Seven bytes per group and a three-byte tail match the 300,002-byte baseline.
    constexpr int groups = 42'857;
    CScript script;
    for (int group = 0; group < groups; ++group) {
        script << OP_3DUP;
        for (int hash = 0; hash < hashes_per_group; ++hash) {
            script << OP_RIPEMD160 << OP_DROP;
        }
    }
    script << OP_2DROP << OP_DROP << OP_TRUE;

    Measure(script, hashes_per_group);
    const auto start = Clock::now();
    for (int pass = 0; pass < passes; ++pass) {
        Measure(script, hashes_per_group);
    }
    const auto elapsed = std::chrono::duration<double>(Clock::now() - start);
    std::cout << passes * script.size() << " bytes of script evaluated serially, "
              << passes * groups * hashes_per_group << " RIPEMD160 calls, "
              << std::fixed << std::setprecision(2) << elapsed.count() << " s\n";
}
} // namespace

int main(int argc, char** argv)
{
    if (argc != 1 && (argc != 2 || std::string_view{argv[1]} != "--serial-ripemd160")) {
        std::cerr << "Usage: tapscript-hash [--serial-ripemd160]\n";
        return EXIT_FAILURE;
    }
    std::cout << "SHA256 implementation " << SHA256AutoDetect() << '\n';
    if (argc == 2) {
        MeasureSerialRipemd160();
        return EXIT_SUCCESS;
    }
    std::array<Sample, 9> samples{{
        {"OP_NOP", OP_NOP},
        {"OP_SHA1", OP_SHA1},
        {"OP_RIPEMD160", OP_RIPEMD160},
        {"OP_SHA256", OP_SHA256},
        {"OP_HASH160", OP_HASH160},
        {"OP_HASH256", OP_HASH256},
        {"OP_DEPTH OP_1SUB OP_ROLL", OP_ROLL},
        {"OP_DEPTH OP_1SUB OP_ROLL", OP_ROLL, 100},
        {"OP_DEPTH OP_1SUB OP_ROLL", OP_ROLL, MAX_STACK_SIZE - 1},
    }};
    for (auto& sample : samples) {
        sample.script = MakeScript(sample.opcode, sample.initial_items);
        Measure(sample.script, sample.initial_items);
    }
    for (std::size_t round = 0; round < SAMPLES; ++round) {
        for (std::size_t offset = 0; offset < samples.size(); ++offset) {
            auto& sample = samples[(round + offset) % samples.size()];
            sample.timings[round] = Measure(sample.script, sample.initial_items) / GROUPS;
        }
    }
    for (auto& sample : samples) {
        std::sort(sample.timings.begin(), sample.timings.end());
        std::cout << sample.name << " (" << sample.initial_items << " stack items) "
                  << std::fixed << std::setprecision(1)
                  << sample.timings[SAMPLES / 2] << " ns/group\n";
    }
}
