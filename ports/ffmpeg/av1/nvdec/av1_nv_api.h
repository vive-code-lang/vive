/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_NV_API_H
#define VIVE_AV1_NV_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av1_nv_begin(uint64_t job, uint64_t width, uint64_t height, uint64_t profile,
                       uint64_t high, uint64_t twelve, uint64_t type, uint64_t refresh,
                       uint64_t external, uint64_t grain_present, uint64_t apply,
                       uint64_t skip, uint64_t first_skip, uint64_t second_skip,
                       uint64_t shift, uint64_t uv_shift, uint64_t primary, uint64_t *status);
bool vive_av1_nv_slice(uint64_t job, uint64_t cols, uint64_t rows, uint64_t first,
                       uint64_t last, uint64_t base, uint64_t size, uint64_t *status);
bool vive_av1_nv_extents(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_av1_nv_cdef(const uint8_t *, size_t, const uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t);
bool vive_av1_nv_segments(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_av1_nv_grain_plane(const uint8_t *, size_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t);

bool ff_vive_av1_nv_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_base(uint64_t job, uint64_t mb_width, uint64_t mb_height,
                         uint64_t reference, uint64_t intra, uint64_t depth,
                         uint64_t fgs, uint64_t grain, uint64_t skip0, uint64_t skip1,
                         uint64_t luma_unit, uint64_t uv_unit);
bool ff_vive_av1_nv_arrays(uint64_t);
bool ff_vive_av1_nv_restoration_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_restoration(uint64_t, uint64_t, uint64_t);
bool ff_vive_av1_nv_map(uint64_t, uint64_t);
bool ff_vive_av1_nv_primary_index(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_primary(uint64_t, uint64_t);
bool ff_vive_av1_nv_motion(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_bind(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_av1_nv_grain(uint64_t);
bool ff_vive_av1_nv_reserve_offsets(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_borrow(uint64_t, uint64_t);
bool ff_vive_av1_nv_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_nv_tile(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_av1_nv_put_range(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_av1_nv_publish(uint64_t, uint64_t);

#endif
