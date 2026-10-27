/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_RATIONAL_H
#define VIVE_AVUTIL_RATIONAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av_reduce(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

typedef bool ViveBinaryRational(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern ViveBinaryRational vive_av_mul_q, vive_av_div_q, vive_av_add_q, vive_av_sub_q;

bool vive_av_d2q(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_av_nearer_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av_find_nearest_q_idx(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_av_q2intfloat(uint64_t, uint64_t, uint64_t *);
bool vive_av_gcd_q(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

#endif
