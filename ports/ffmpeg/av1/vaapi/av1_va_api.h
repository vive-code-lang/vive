/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_VAAPI_API_H
#define VIVE_AV1_VAAPI_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_av1_va_cdef(const uint8_t *primary, size_t primary_count,
                      const uint8_t *secondary, size_t secondary_count,
                      uint8_t *strengths, size_t capacity, uint64_t bits);
bool vive_av1_va_close(uint64_t job, uint64_t *status);
bool vive_av1_va_copy(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity);
bool vive_av1_va_end(uint64_t job, uint64_t export_grain, uint64_t apply_grain,
                     uint64_t refresh_flags, uint64_t *status);
bool vive_av1_va_extents(const uint8_t *extents, size_t extent_count,
                         uint8_t *words, size_t byte_capacity, uint64_t count, uint64_t big_endian);
bool vive_av1_va_grain_plane(const uint8_t *coords, size_t coord_count, const uint8_t *gains, size_t gain_count,
                             const uint8_t *coeffs, size_t coeff_count, uint8_t *points, size_t point_capacity,
                             uint8_t *scaling, size_t scaling_capacity, uint8_t *ar, size_t ar_capacity,
                             uint64_t count);
bool vive_av1_va_open(uint64_t job, uint64_t *status);
bool vive_av1_va_segments(const uint8_t *enabled, size_t flag_count, const uint8_t *values, size_t value_bytes,
                          uint8_t *masks, size_t mask_capacity, uint8_t *clipped, size_t byte_capacity,
                          uint64_t big_endian);
bool vive_av1_va_slice(uint64_t job, uint64_t first, uint64_t last, uint64_t capacity, uint64_t *status);
bool vive_av1_va_start(uint64_t job, uint64_t profile, uint64_t high_depth, uint64_t twelve_bit,
                       uint64_t export_grain, uint64_t apply_grain, uint64_t sequence_grain,
                       uint64_t superres, uint64_t coded_denom, uint64_t restoration_y,
                       uint64_t restoration_cb, uint64_t restoration_cr, uint64_t frame_type,
                       uint64_t show, uint64_t *status);

#define VA_AV1_ALLOC ff_vive_av1_va_alloc
bool VA_AV1_ALLOC(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_ARRAYS ff_vive_av1_va_arrays
bool VA_AV1_ARRAYS(uint64_t);
#define VA_AV1_BAD_PROFILE ff_vive_av1_va_bad_profile
bool VA_AV1_BAD_PROFILE(uint64_t, uint64_t);
#define VA_AV1_BIND_REF ff_vive_av1_va_bind_ref
bool VA_AV1_BIND_REF(uint64_t, uint64_t, uint64_t);
#define VA_AV1_CACHED ff_vive_av1_va_cached
bool VA_AV1_CACHED(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_CANCEL ff_vive_av1_va_cancel
bool VA_AV1_CANCEL(uint64_t);
#define VA_AV1_FREE ff_vive_av1_va_free
bool VA_AV1_FREE(uint64_t, uint64_t);
#define VA_AV1_FREE_SLICES ff_vive_av1_va_free_slices
bool VA_AV1_FREE_SLICES(uint64_t);
#define VA_AV1_GET_GRAIN ff_vive_av1_va_get_grain
bool VA_AV1_GET_GRAIN(uint64_t, uint64_t *);
#define VA_AV1_GRAIN_PLANE ff_vive_av1_va_grain_plane
bool VA_AV1_GRAIN_PLANE(uint64_t, uint64_t);
#define VA_AV1_GROW ff_vive_av1_va_grow
bool VA_AV1_GROW(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_HELD ff_vive_av1_va_held
bool VA_AV1_HELD(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_INIT ff_vive_av1_va_init
bool VA_AV1_INIT(uint64_t, uint64_t *);
#define VA_AV1_ISSUE ff_vive_av1_va_issue
bool VA_AV1_ISSUE(uint64_t, uint64_t *);
#define VA_AV1_MARK ff_vive_av1_va_mark
bool VA_AV1_MARK(uint64_t, uint64_t, uint64_t);
#define VA_AV1_PICTURE_BUFFER ff_vive_av1_va_picture_buffer
bool VA_AV1_PICTURE_BUFFER(uint64_t, uint64_t *);
#define VA_AV1_PREPARE ff_vive_av1_va_prepare
bool VA_AV1_PREPARE(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#define VA_AV1_REF_GRAIN ff_vive_av1_va_ref_grain
bool VA_AV1_REF_GRAIN(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_SLICE_BUFFER ff_vive_av1_va_slice_buffer
bool VA_AV1_SLICE_BUFFER(uint64_t, uint64_t, uint64_t *);
#define VA_AV1_SLICE_PARAM ff_vive_av1_va_slice_param
bool VA_AV1_SLICE_PARAM(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#define VA_AV1_UNINIT ff_vive_av1_va_uninit
bool VA_AV1_UNINIT(uint64_t, uint64_t *);
#define VA_AV1_UNREF ff_vive_av1_va_unref
bool VA_AV1_UNREF(uint64_t, uint64_t);
#define VA_AV1_WARP ff_vive_av1_va_warp
bool VA_AV1_WARP(uint64_t, uint64_t, uint64_t);
#endif
