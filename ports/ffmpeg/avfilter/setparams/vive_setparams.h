/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SETPARAMS_H
#define VIVE_SETPARAMS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_setparams_init(uint64_t field_only, uint64_t field, uint64_t range,
                         uint64_t *new_field, uint64_t *new_range, uint64_t *other);
bool vive_setparams_query(uint64_t space, uint64_t range, uint64_t alpha, uint64_t *mask);
bool vive_setparams_frame(uint64_t mode, uint64_t flags, uint64_t interlaced, uint64_t top_field_first,
                          uint64_t opt_range, uint64_t range, uint64_t opt_primaries, uint64_t primaries,
                          uint64_t opt_trc, uint64_t trc, uint64_t opt_space, uint64_t space,
                          uint64_t opt_chroma, uint64_t chroma, uint64_t opt_alpha, uint64_t alpha,
                          uint64_t *out_flags, uint64_t *out_range, uint64_t *out_primaries,
                          uint64_t *out_trc, uint64_t *out_space, uint64_t *out_chroma, uint64_t *out_alpha);
#endif
