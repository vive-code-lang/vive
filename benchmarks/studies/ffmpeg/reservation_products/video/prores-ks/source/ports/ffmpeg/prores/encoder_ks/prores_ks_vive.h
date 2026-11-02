/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef PRORES_KS_VIVE_H
#define PRORES_KS_VIVE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_ks_write_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ks_estimate_coefficients(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ks_alpha_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ks_gather_tile(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ks_quant_matrix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_ks_trellis(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ks_trace_quants(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_ks_frame_header(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ks_picture_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_ks_slice_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ks_store_size(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#if defined(VIVE_FFMPEG_HOST_PROTOTYPES_ONLY)
static inline bool ff_ks_dct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_estimate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
static inline bool ff_ks_alpha_rate(uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_record(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_traceback(uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_input(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_acquire(uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_header(uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_plan(uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_quant(uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_emit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_ks_slice_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_picture_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_store(uint64_t, uint64_t, uint64_t, uint64_t);
static inline bool ff_ks_publish(uint64_t, uint64_t);
static inline bool ff_ks_discard(uint64_t);
#endif
#endif
