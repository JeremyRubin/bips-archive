#ifndef P2MR_LOOKBACK_LZ4_H
#define P2MR_LOOKBACK_LZ4_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    const uint8_t *data;
    size_t len;
} RsSpan;

enum {
    RS_LZ4_WINDOW = 16384,
    RS_LZ4_PROGRAM_LIMIT = 4000000,
    RS_LZ4_HASH_SLOTS = 8192,
    RS_LOOKBACK_MIN_SHIFT = 14,
    RS_LOOKBACK_MAX_SHIFT = 16,
};

typedef struct {
    uint32_t positions[RS_LZ4_HASH_SLOTS];
    uint16_t previous[RS_LZ4_WINDOW];
} RsLz4Encoder;

/* Encode one raw LZ4 block with a fresh 16 KiB history. The caller can
 * encode successive frames with the same scratch. Zero signals failure. */
size_t rs_lz4_encode(RsLz4Encoder *scratch, RsSpan input, uint8_t *output, size_t capacity);

/* Encode one independent frame including its four-byte header. The
 * caller supplies the total decoded size and frame shift before the frames. */
size_t rs_lookback_frame(RsLz4Encoder *scratch, RsSpan input, uint8_t *output, size_t capacity);

typedef enum {
    RS_LZ4_TOKEN, RS_LZ4_LITERAL, RS_LZ4_MATCH, RS_LZ4_DONE, RS_LZ4_BAD,
} RsLz4Phase;

typedef struct {
    RsSpan input;
    uint8_t *history;
    uint32_t capacity, size, produced, pending, literal_size, distance;
    uint32_t sequences, sequence_limit;
    size_t cursor;
    uint8_t match_code;
    RsLz4Phase phase;
} RsLz4Decoder;

/* Start an independent block. The history capacity must be a power of
 * two at least as large as the lookback. Input and history are disjoint. */
bool rs_lz4_begin(RsLz4Decoder *decoder, RsSpan input, uint32_t size,
                  uint8_t *history, uint32_t capacity, uint32_t sequence_limit);

/* Produce at most limit bytes in one contiguous view into history.
 * Consume the view before pulling again. A successful empty view
 * indicates a finished block. Errors are sticky until the next begin. */
bool rs_lz4_pull(RsLz4Decoder *decoder, uint32_t limit, RsSpan *output);

#endif
