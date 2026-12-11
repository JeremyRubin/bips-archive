// SPDX-License-Identifier: BSD-3-Clause
#define _POSIX_C_SOURCE 200809L
#include "lz4.h"

#include <time.h>

static uint64_t sink;

static uint32_t le32(const uint8_t *p)
{
    return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static bool decode_item(const uint8_t *wire, size_t length, uint8_t history[RS_LZ4_WINDOW],
                        uint64_t *checksum)
{
    if (length < 5 || wire[4] != 14) return false;
    const uint32_t size = le32(wire);
    if (size > RS_LZ4_PROGRAM_LIMIT) return false;
    size_t cursor = 5;
    uint32_t position = 0;
    while (position < size) {
        if (length - cursor < 4) return false;
        const uint32_t header = le32(wire + cursor);
        const uint32_t payload = header & UINT32_C(0x7fffffff);
        cursor += 4;
        if (!payload || payload > length - cursor) return false;
        uint32_t frame_size = size - position;
        if (frame_size > RS_LZ4_WINDOW) frame_size = RS_LZ4_WINDOW;
        const RsSpan block = {wire + cursor, payload};
        if (header >> 31) {
            if (payload != frame_size) return false;
            *checksum += block.data[0] + block.data[payload - 1];
        } else {
            RsLz4Decoder decoder;
            RsSpan decoded;
            if (!rs_lz4_begin(&decoder, block, frame_size, history, RS_LZ4_WINDOW, UINT32_MAX) ||
                !rs_lz4_pull(&decoder, RS_LZ4_WINDOW, &decoded) ||
                decoder.phase != RS_LZ4_DONE || decoded.len != frame_size) return false;
            *checksum += decoded.data[0] + decoded.data[decoded.len - 1];
        }
        position += frame_size;
        cursor += payload;
    }
    return cursor == length;
}

uint64_t rs_time_batch(const uint8_t *wire, size_t length, uint32_t repetitions)
{
    uint8_t history[RS_LZ4_WINDOW];
    uint64_t checksum = sink;
    struct timespec begin, end;
    if (clock_gettime(CLOCK_MONOTONIC, &begin)) return 0;
    for (uint32_t i = 0; i < repetitions; ++i) {
        if (!decode_item(wire, length, history, &checksum)) return 0;
    }
    if (clock_gettime(CLOCK_MONOTONIC, &end)) return 0;
    sink = checksum;
    const uint64_t start_ns = (uint64_t)begin.tv_sec * UINT64_C(1000000000) + begin.tv_nsec;
    const uint64_t end_ns = (uint64_t)end.tv_sec * UINT64_C(1000000000) + end.tv_nsec;
    return end_ns > start_ns ? end_ns - start_ns : 0;
}
