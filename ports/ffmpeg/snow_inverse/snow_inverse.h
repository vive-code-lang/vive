/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SNOW_INVERSE_H
#define VIVE_FFMPEG_SNOW_INVERSE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vsi_cached_pair(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsi_cursor(uint64_t, uint64_t, uint64_t *);
bool vsi_dsp_horizontal(uint64_t, uint64_t, uint64_t);
bool vsi_dsp_vertical(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsi_horizontal(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsi_lift(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsi_save_cursor(uint64_t, uint64_t, uint64_t);
bool vsi_source_row(uint64_t, uint64_t, uint64_t *);
bool vsi_store_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsip_buffer(uint64_t, uint64_t, uint64_t);
bool vsip_cell(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsip_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsip_free_buffer(uint64_t, uint64_t);
bool vsip_free_table(uint64_t, uint64_t);
bool vsip_map(uint64_t, uint64_t);
bool vsip_put_cell(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsip_set_top(uint64_t, uint64_t);
bool vsip_size(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vsip_stack(uint64_t, uint64_t);
bool vsip_top(uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_inverse_begin(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_inverse_lift(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_inverse_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_inverse_packed_row(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_snow_inverse_packed_vertical(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_snow_inverse_row(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_inverse_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_inverse_vertical97(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_snow_pool_destroy(uint64_t);
bool vive_snow_pool_flush(uint64_t);
bool vive_snow_pool_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_snow_pool_load(uint64_t, uint64_t, uint64_t *);
bool vive_snow_pool_release(uint64_t, uint64_t);
#endif
#endif
