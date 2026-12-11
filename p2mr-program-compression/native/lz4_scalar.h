// SPDX-License-Identifier: BSD-3-Clause
#ifndef P2MR_LZ4_SCALAR_H
#define P2MR_LZ4_SCALAR_H

#include <stdint.h>

/* Fixed-width arithmetic for the generated window helpers. Narrowing
 * keeps the low bits. Shift counts wrap at the operand width. */
static inline uint32_t p2mr_u32_add(uint32_t left, uint32_t right)
{
    return (uint32_t)((uint64_t)left + right);
}

static inline uint32_t p2mr_u32_sub(uint32_t left, uint32_t right)
{
    return (uint32_t)((uint64_t)left - right);
}

static inline uint8_t p2mr_u32_equal(uint32_t left, uint32_t right)
{
    return left == right;
}

static inline uint8_t p2mr_u32_at_most(uint32_t left, uint32_t right)
{
    return left <= right;
}

static inline uint32_t p2mr_u32_and(uint32_t left, uint32_t right)
{
    return left & right;
}

static inline uint32_t p2mr_u32_shift_left(uint32_t value, uint32_t count)
{
    return (uint32_t)((uint64_t)value << (count & UINT32_C(31)));
}

static inline uint8_t p2mr_u32_to_u8(uint32_t value)
{
    return (uint8_t)value;
}

static inline uint8_t p2mr_u8_mod(uint8_t value, uint8_t divisor)
{
    // The remainder by zero is the dividend.
    if (divisor == 0) return value;
    return (uint8_t)(value % divisor);
}

static inline uint8_t p2mr_u8_shift_right(uint8_t value, uint8_t count)
{
    return (uint8_t)(value >> (count & 7u));
}

static inline uint32_t p2mr_u8_to_u32(uint8_t value)
{
    return value;
}

#endif
