/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_RATIONAL_H
#define VIVE_AVUTIL_RATIONAL_H

#include <stdbool.h>
#include <stdint.h>

bool vive_av_reduce(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

typedef bool ViveBinaryRational(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern ViveBinaryRational vive_av_mul_q, vive_av_div_q, vive_av_add_q, vive_av_sub_q;

#endif
