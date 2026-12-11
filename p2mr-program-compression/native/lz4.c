#include "lz4.h"
#include "lz4_window.h"

#include <string.h>

enum { LZ4_MIN_MATCH = 4, LZ4_LAST_LITERALS = 5, LZ4_MATCH_MARGIN = 12, LZ4_PROBES = 8 };

static uint32_t word(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static size_t extension_size(uint32_t value)
{
    return value < 15 ? 0 : (value - 15) / 255 + 1;
}

static uint8_t *emit_extension(uint8_t *output, uint32_t value)
{
    if (value < 15) return output;
    value -= 15;
    while (value >= 255) {
        *output++ = 255;
        value -= 255;
    }
    *output++ = (uint8_t)value;
    return output;
}

static size_t emit_sequence(uint8_t *output, size_t capacity, const uint8_t *literals,
                            uint32_t length, uint32_t distance, uint32_t match)
{
    uint32_t code = distance ? match - LZ4_MIN_MATCH : 0;
    size_t size = 1 + extension_size(length) + length + (distance ? 2 + extension_size(code) : 0);
    if (size > capacity) return 0;
    *output++ = p2mr_lz4_token(length, code);
    output = emit_extension(output, length);
    if (length) memcpy(output, literals, length);
    output += length;
    if (distance) {
        *output++ = (uint8_t)distance;
        *output++ = (uint8_t)(distance >> 8);
        emit_extension(output, code);
    }
    return size;
}

static uint32_t remember(RsLz4Encoder *scratch, uint32_t sequence, uint32_t pos)
{
    const uint32_t slot = (sequence * UINT32_C(2654435761)) >> 19;
    const uint32_t entry = scratch->positions[slot];
    uint32_t gap = entry ? pos + 1 - entry : 0;
    scratch->positions[slot] = pos + 1;
    scratch->previous[pos & (RS_LZ4_WINDOW - 1)] = gap <= RS_LZ4_WINDOW ? (uint16_t)gap : 0;
    return entry;
}

size_t rs_lz4_encode(RsLz4Encoder *scratch, RsSpan input, uint8_t *output, size_t capacity)
{
    if (!scratch || !output || (!input.data && input.len) || input.len > RS_LZ4_PROGRAM_LIMIT)
        return 0;
    const uint32_t size = (uint32_t)input.len;
    const uint8_t *src = input.data;
    memset(scratch->positions, 0, sizeof(scratch->positions));
    uint32_t pos = 0, anchor = 0;
    size_t written = 0;
    while (size - pos >= LZ4_MATCH_MARGIN) {
        const uint32_t sequence = word(src + pos);
        uint32_t entry = remember(scratch, sequence, pos);
        uint32_t match_at = 0, match = 0;
        const uint32_t end = size - LZ4_LAST_LITERALS;
        for (unsigned probe = 0; entry && probe < LZ4_PROBES; ++probe) {
            const uint32_t at = entry - 1;
            const uint32_t distance = pos - at;
            if (distance > RS_LZ4_WINDOW || pos + match == end) break;
            if (word(src + at) == sequence && src[at + match] == src[pos + match]) {
                uint32_t n = LZ4_MIN_MATCH;
                while (pos + n < end && src[pos + n] == src[at + n]) ++n;
                if (n > match) {
                    match = n;
                    match_at = at;
                }
            }
            /* Inserting pos replaced the link for pos - WINDOW. That
             * candidate is legal. Every older candidate is out of range. */
            if (distance == RS_LZ4_WINDOW) break;
            uint16_t gap = scratch->previous[at & (RS_LZ4_WINDOW - 1)];
            entry = gap ? entry - gap : 0;
        }
        if (!match) {
            ++pos;
            continue;
        }
        const size_t used = emit_sequence(output + written, capacity - written, src + anchor,
                                          pos - anchor, pos - match_at, match);
        if (!used) return 0;
        written += used;
        anchor = pos + match;
        for (++pos; pos < anchor; ++pos) remember(scratch, word(src + pos), pos);
    }
    const size_t used = emit_sequence(output + written, capacity - written, src ? src + anchor : NULL,
                                      size - anchor, 0, 0);
    return used ? written + used : 0;
}

size_t rs_lookback_frame(RsLz4Encoder *scratch, RsSpan input, uint8_t *output, size_t capacity)
{
    if (!scratch || !output || capacity < 4 || !input.data || !input.len ||
        input.len > (UINT32_C(1) << RS_LOOKBACK_MAX_SHIFT)) return 0;
    const size_t compressed_limit = capacity - 4 < input.len - 1 ? capacity - 4 : input.len - 1;
    size_t used = rs_lz4_encode(scratch, input, output + 4, compressed_limit);
    uint32_t header;
    if (used) {
        header = (uint32_t)used;
    } else {
        if (input.len > capacity - 4) return 0;
        memcpy(output + 4, input.data, input.len);
        used = input.len;
        header = (UINT32_C(1) << 31) | (uint32_t)used;
    }
    for (unsigned i = 0; i < 4; ++i) output[i] = (uint8_t)(header >> (8 * i));
    return 4 + used;
}

bool rs_lz4_begin(RsLz4Decoder *d, RsSpan input, uint32_t size,
                  uint8_t *history, uint32_t capacity, uint32_t sequence_limit)
{
    if (!d) return false;
    *d = (RsLz4Decoder){.phase = RS_LZ4_BAD};
    if (!input.data || !input.len || !history || capacity < RS_LZ4_WINDOW ||
        (capacity & (capacity - 1)) || size > RS_LZ4_PROGRAM_LIMIT) return false;
    *d = (RsLz4Decoder){.input = input, .history = history, .capacity = capacity, .size = size,
                        .sequence_limit = sequence_limit, .phase = RS_LZ4_TOKEN};
    return true;
}

static bool decode_length(RsLz4Decoder *d, uint32_t code, uint32_t base, uint32_t room, uint32_t *length)
{
    uint32_t len = code + base;
    if (len > room) return false;
    if (code == 15) {
        uint8_t byte;
        do {
            if (d->cursor == d->input.len) return false;
            byte = d->input.data[d->cursor++];
            len = p2mr_lz4_extend(len, byte, room);
            if (len == 0xffffffffU) return false;
        } while (byte == 255);
    }
    *length = len;
    return true;
}

static bool begin_literals(RsLz4Decoder *d)
{
    if (d->cursor == d->input.len || d->sequences == d->sequence_limit) return false;
    ++d->sequences;
    uint8_t token = d->input.data[d->cursor++];
    d->match_code = (uint8_t)p2mr_lz4_match_code(token);
    if (!decode_length(d, p2mr_lz4_literal_code(token), 0, d->size - d->produced, &d->pending) ||
        d->pending > d->input.len - d->cursor) return false;
    d->literal_size = d->pending;
    d->phase = RS_LZ4_LITERAL;
    return true;
}

static bool after_literals(RsLz4Decoder *d)
{
    if (d->cursor == d->input.len) {
        if (d->produced != d->size || (d->sequences > 1 && d->literal_size < LZ4_LAST_LITERALS)) return false;
        d->phase = RS_LZ4_DONE;
        return true;
    }
    const uint32_t room = d->size - d->produced;
    if (d->input.len - d->cursor < 2 || room < LZ4_MATCH_MARGIN) return false;
    const uint8_t *offset = d->input.data + d->cursor;
    d->distance = (uint32_t)offset[0] | (uint32_t)offset[1] << 8;
    d->cursor += 2;
    if (!p2mr_lz4_valid_distance(d->distance, d->produced) ||
        !decode_length(d, d->match_code, LZ4_MIN_MATCH, room - LZ4_LAST_LITERALS, &d->pending)) return false;
    d->phase = RS_LZ4_MATCH;
    return true;
}

static void copy_match(RsLz4Decoder *d, uint32_t dst, uint32_t count)
{
    uint8_t *history = d->history;
    uint32_t src = p2mr_lz4_ring_index(d->produced - d->distance, d->capacity);
    if (d->distance == 1) {
        memset(history + dst, history[src], count);
        return;
    }
    while (count) {
        /* Within this piece the source precedes the destination logically.
         * A ring wrap can still make their physical addresses overlap. */
        uint32_t piece = p2mr_lz4_match_piece(src, count, d->distance, d->capacity);
        memmove(history + dst, history + src, piece);
        dst += piece;
        src = p2mr_lz4_ring_index(src + piece, d->capacity);
        count -= piece;
    }
}

bool rs_lz4_pull(RsLz4Decoder *d, uint32_t limit, RsSpan *output)
{
    if (!d || !output || !limit || d->phase == RS_LZ4_BAD) return false;
    const uint32_t start = p2mr_lz4_ring_index(d->produced, d->capacity);
    const uint32_t target = d->produced + p2mr_lz4_span_length(start, limit, d->capacity);
    uint32_t write = start;
    while (d->phase != RS_LZ4_DONE) {
        if (d->phase == RS_LZ4_TOKEN && !begin_literals(d)) goto invalid;
        const uint32_t count = p2mr_lz4_span_length(d->produced, d->pending, target);
        if (count) {
            if (d->phase == RS_LZ4_LITERAL) {
                memcpy(d->history + write, d->input.data + d->cursor, count);
                d->cursor += count;
            } else {
                copy_match(d, write, count);
            }
            d->produced += count;
            d->pending -= count;
            write += count;
        }
        if (d->pending) break;
        if (d->phase == RS_LZ4_LITERAL) {
            if (!after_literals(d)) goto invalid;
        } else {
            d->phase = RS_LZ4_TOKEN;
        }
        if (d->produced == target) break;
    }
    *output = (RsSpan){d->history + start, write - start};
    return true;

invalid:
    d->phase = RS_LZ4_BAD;
    return false;
}
