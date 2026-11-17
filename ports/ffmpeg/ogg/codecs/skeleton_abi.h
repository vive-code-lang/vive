/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_SKELETON_H
#define VIVE_OGG_SKELETON_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_skeleton_classify(uint64_t context);
bool ff_vive_skeleton_clock(uint64_t context, uint64_t numerator, uint64_t denominator);
bool ff_vive_skeleton_prior(uint64_t context, uint64_t index, uint64_t *prior);
bool ff_vive_skeleton_install(uint64_t context, uint64_t index, uint64_t granule);
bool ff_vive_skeleton_warn(uint64_t context, uint64_t reason, uint64_t first, uint64_t second);

bool vive_ogg_skeleton_read(uint64_t, const uint8_t *, size_t, uint64_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
