/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2K_TIER1_H
#define VIVE_J2K_TIER1_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static inline bool ff_vive_j2k_byte(uint64_t address, uint64_t *out)
{
    *out = *(const uint8_t *)(uintptr_t)address;
    return true;
}

static inline bool ff_vive_j2k_set_byte(uint64_t address, uint64_t value)
{
    *(uint8_t *)(uintptr_t)address = value;
    return true;
}

bool ff_vive_j2k_open_segment(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_j2k_report(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_j2k_read_bit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_j2k_reset_contexts(uint64_t);
bool ff_vive_j2k_cursor(uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2k_decode_block(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t *result);
bool vive_j2k_dequant(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result);
bool vive_j2k_mq_decode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_j2k_mq_encode(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
bool vive_j2k_mq_flush(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1);
bool vive_j2k_mq_reset(uint8_t *p0, size_t n0);
bool vive_j2k_mq_start_decode(uint64_t x0, uint64_t *result0, uint64_t *result1);
bool vive_j2k_mq_start_encode(uint64_t x0, uint64_t *result0, uint64_t *result1);
#endif
#endif
