// SPDX-License-Identifier: BSD-3-Clause
#include "lz4.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

#ifdef NDEBUG
#error "Codec tests require assertions"
#endif

static RsLz4Encoder encoder;
static uint8_t input[RS_LZ4_PROGRAM_LIMIT], encoded[RS_LZ4_PROGRAM_LIMIT + 20000];
static uint8_t history[RS_LZ4_WINDOW];

static bool round_trip(RsSpan block, size_t size, uint32_t pull_size)
{
    RsLz4Decoder d;
    assert(rs_lz4_begin(&d, block, (uint32_t)size, history, sizeof(history), UINT32_MAX));
    size_t pos = 0;
    do {
        RsSpan part;
        if (!rs_lz4_pull(&d, pull_size, &part)) {
            assert(d.phase == RS_LZ4_BAD && !rs_lz4_pull(&d, 1, &part));
            return false;
        }
        assert(part.len <= pull_size && part.len <= size - pos);
        assert(memcmp(input + pos, part.data, part.len) == 0);
        pos += part.len;
    } while (d.phase != RS_LZ4_DONE);
    assert(pos == size);
    return true;
}

/* One long literal run, an eight-byte match, then a five-byte tail.
 * Vary the distance independently of the bytes already produced. */
static RsSpan offset_block(uint32_t prefix, uint32_t distance)
{
    size_t pos = 0;
    encoded[pos++] = 0xf4;
    uint32_t extension = prefix - 15;
    while (extension >= 255) {
        encoded[pos++] = 255;
        extension -= 255;
    }
    encoded[pos++] = (uint8_t)extension;
    memcpy(encoded + pos, input, prefix);
    pos += prefix;
    encoded[pos++] = (uint8_t)distance;
    encoded[pos++] = (uint8_t)(distance >> 8);
    encoded[pos++] = 0x50;
    memcpy(encoded + pos, input + prefix + 8, 5);
    return (RsSpan){encoded, pos + 5};
}

static void frame_vectors(void)
{
    static const uint8_t compressed[] = {
        0x0b, 0, 0, 0, 0x1f, 0x61, 1, 0, 7, 0x50, 0x61, 0x61, 0x61, 0x61, 0x51,
    };
    memset(input, 0x61, 31);
    input[31] = 0x51;
    size_t len = rs_lookback_frame(&encoder, (RsSpan){input, 32}, encoded, sizeof(encoded));
    assert(len == sizeof(compressed) && memcmp(encoded, compressed, len) == 0);
    assert(round_trip((RsSpan){encoded + 4, len - 4}, 32, 1));

    static const uint8_t raw[] = {1, 0, 0, 0x80, 0x51};
    input[0] = 0x51;
    len = rs_lookback_frame(&encoder, (RsSpan){input, 1}, encoded, sizeof(encoded));
    assert(len == sizeof(raw) && memcmp(encoded, raw, len) == 0);
}

int main(void)
{
    frame_vectors();
    uint32_t random = 1;
    for (size_t i = 0; i < sizeof(input); ++i) {
        random = random * UINT32_C(1664525) + UINT32_C(1013904223);
        input[i] = (uint8_t)(random >> 24);
    }
    memcpy(input + RS_LZ4_WINDOW, input, 8);
    assert(round_trip(offset_block(RS_LZ4_WINDOW, RS_LZ4_WINDOW), RS_LZ4_WINDOW + 13, 1));
    assert(!round_trip(offset_block(RS_LZ4_WINDOW + 1, RS_LZ4_WINDOW + 1), RS_LZ4_WINDOW + 14, 63));
    assert(!round_trip(offset_block(16, 17), 29, 7));
    assert(!round_trip(offset_block(16, 0), 29, 7));

    static const uint32_t lengths[] = {0, 1, 5, 13, 15, 16, 270, 16383, 16384, 16385, 100000};
    for (size_t i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i) {
        const uint32_t size = lengths[i];
        size_t count = rs_lz4_encode(&encoder, (RsSpan){input, size}, encoded, sizeof(encoded));
        assert(count && round_trip((RsSpan){encoded, count}, size, 19));
        if (count > 1) assert(!round_trip((RsSpan){encoded, count - 1}, size, 31));
    }
    assert(!rs_lz4_encode(&encoder, (RsSpan){input, 100}, encoded, 1));
    memset(input, 0xab, sizeof(input));
    size_t count = rs_lz4_encode(&encoder, (RsSpan){input, sizeof(input)}, encoded, sizeof(encoded));
    assert(count && round_trip((RsSpan){encoded, count}, sizeof(input), 173));
    RsLz4Decoder d;
    RsSpan part;
    assert(!rs_lz4_begin(&d, (RsSpan){encoded, count}, sizeof(input) + 1, history, sizeof(history), 2));
    assert(rs_lz4_begin(&d, (RsSpan){encoded, count}, sizeof(input), history, sizeof(history), 0));
    assert(!rs_lz4_pull(&d, 1, &part));
    puts("Framed vectors, range, overlap, cutoff, and incremental round trips passed.");
}
