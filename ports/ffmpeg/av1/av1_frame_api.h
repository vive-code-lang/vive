/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_FRAME_API_H
#define VIVE_AV1_FRAME_API_H
#include "av1_receive_api.h"
#include "av1_context_api.h"
#include "av1_output_api.h"
#include "av1_lifetime_api.h"
#include "av1_vt_api.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_av1_derive_prediction(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_av1_tiles(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_motion_flags(uint64_t job, uint64_t ref, uint64_t *global, uint64_t *rot, uint64_t *translation);
bool ff_vive_av1_motion_wire(uint64_t job, uint64_t ref, uint64_t idx, uint64_t *encoded);
bool ff_vive_av1_motion_prior(uint64_t job, uint64_t prior, uint64_t ref, uint64_t idx, uint64_t *value);
bool ff_vive_av1_motion_store(uint64_t job, uint64_t ref, uint64_t mode, uint64_t a, uint64_t b, uint64_t c,
                              uint64_t d, uint64_t e, uint64_t f);
bool ff_vive_av1_motion_invalid(uint64_t job, uint64_t ref, uint64_t invalid);
bool ff_vive_av1_header_ref(uint64_t job, uint64_t i, uint64_t *ref);
bool ff_vive_av1_saved_order(uint64_t job, uint64_t ref, uint64_t *hint, uint64_t *present, uint64_t *frame_hint);
bool ff_vive_av1_store_order(uint64_t job, uint64_t i, uint64_t hint, uint64_t bias);
bool ff_vive_av1_store_skip(uint64_t job, uint64_t first, uint64_t second);
bool ff_vive_av1_segment(uint64_t job, uint64_t i, uint64_t *active, uint64_t *delta);
bool ff_vive_av1_grain_copy(uint64_t job, uint64_t index);
bool ff_vive_av1_grain_seed(uint64_t job, uint64_t seed);
bool ff_vive_av1_store_frame(uint64_t job, uint64_t order, uint64_t lossless, uint64_t integer);
bool ff_vive_av1_tile(uint64_t job, uint64_t n, uint64_t offset, uint64_t size, uint64_t row, uint64_t col);
#endif
