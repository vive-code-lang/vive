/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KE_H
#define VIVE_J2KE_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include "j2ke_tier1.h"
#include "j2ke_tier2.h"

bool ff_vive_j2ke_budget(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_j2ke_cblk(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_j2ke_encode_tile(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_j2ke_layer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_j2ke_pass(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_j2ke_precinct(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_j2ke_rescale(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_j2ke_resolution(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_j2ke_trial(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2ke_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_j2ke_frame(uint64_t x0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t *result0, uint64_t *result1);
bool vive_j2ke_rates(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, const uint8_t *p9, size_t n9, uint64_t x10);
#endif
#endif
