/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_H274_H
#define VIVE_FFMPEG_H274_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vfg_cached(uint64_t, uint64_t, uint64_t *);
bool ff_vfg_component(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vfg_yuv_frame(uint64_t, uint64_t *);
bool ff_vfg_shape(uint64_t, uint64_t *, uint64_t *);
bool ff_vfg_lock(void);
bool ff_vfg_make(uint64_t, uint64_t);
bool ff_vfg_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vfg_publish(uint64_t, uint64_t);
bool ff_vfg_render(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vfg_unlock(void);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h274_pattern(uint8_t *tile, size_t tile_bytes, uint8_t *tmp, size_t tmp_bytes,
                       const uint8_t *gaussian, size_t gaussian_bytes, const uint8_t *matrix,
                       size_t matrix_bytes, const uint8_t *seeds, size_t seeds_bytes,
                       uint64_t horizontal, uint64_t vertical, uint64_t big_endian);
bool vive_h274_render(uint8_t *dst, size_t dst_bytes, const uint8_t *tile, size_t tile_bytes,
                      uint64_t at, uint64_t stride, uint64_t offset, uint64_t scale,
                      uint64_t shift, uint64_t deblock);
bool vive_h274_plane(const uint8_t *src, size_t src_bytes, const uint8_t *tail, size_t tail_bytes,
                     uint8_t *dst, size_t dst_bytes,
                     const uint8_t *lower, size_t lower_bytes, const uint8_t *upper, size_t upper_bytes,
                     const uint8_t *model, size_t model_bytes, uint64_t width, uint64_t height,
                     uint64_t src_at, uint64_t in_step, uint64_t dst_at, uint64_t out_step,
                     uint64_t present, uint64_t intervals, uint64_t chroma, uint64_t big_endian,
                     uint64_t scale_shift, uint64_t seed, uint64_t shared, uint64_t middle);
bool vive_h274_supported(uint64_t model, uint64_t yuv420p, uint64_t *supported);
bool vive_h274_film_grain(const uint8_t *seeds, size_t seeds_bytes, uint64_t frames,
                          uint64_t seed, uint64_t model, uint64_t big_endian, uint64_t *supported);
#endif
#endif
