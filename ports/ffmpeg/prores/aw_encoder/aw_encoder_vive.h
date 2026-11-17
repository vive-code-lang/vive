/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_AW_H
#define VIVE_PRORES_AW_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_aw_prepare(uint64_t job, uint64_t plane, uint64_t x, uint64_t y,
                        uint64_t count, uint64_t role, uint64_t field, uint64_t edge);
bool ff_vive_aw_plane(uint64_t job, uint64_t plane, uint64_t count, uint64_t qp,
                      uint8_t *dst, size_t cap, uint64_t *size);
bool ff_vive_aw_alpha(uint64_t job, uint64_t x, uint64_t y, uint64_t count,
                      uint64_t field, uint8_t *dst, size_t cap, uint64_t *size);
bool ff_vive_aw_messages(uint64_t job, uint64_t field, uint64_t invalid);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_prores_aw_config(uint64_t width, uint64_t height, uint64_t vendor_bytes, uint64_t pixel,
                           uint64_t requested, uint64_t automatic, uint64_t *status,
                           uint64_t *profile, uint64_t *edge_bytes, uint64_t *alpha_bytes, uint64_t *tag);
bool vive_prores_aw_quantizers(uint8_t *luma, size_t ly, uint8_t *chroma, size_t lc,
                               uint8_t *scan, size_t ls, uint64_t profile,
                               uint64_t big, uint64_t interlaced);
bool vive_prores_aw_capacity(uint64_t width, uint64_t height, uint64_t padding, uint64_t *capacity);
bool vive_prores_aw_encode(uint64_t job, uint8_t *dst, size_t len, const uint8_t *vendor, size_t lv,
                           uint64_t width, uint64_t height, uint64_t profile, uint64_t pixel,
                           uint64_t interlaced, uint64_t top, uint64_t input_interlaced,
                           uint64_t primaries, uint64_t transfer, uint64_t matrix, uint64_t *size);
bool vive_prores_aw_blocks(const uint8_t *src, size_t ls, uint8_t *dst, size_t ld,
                           uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                           uint64_t x, uint64_t y, uint64_t count, uint64_t role,
                           uint64_t field, uint64_t edge, uint64_t big);
bool vive_prores_aw_coefficients(const uint8_t *blocks, size_t lb, const uint8_t *qmat, size_t lq,
                                 const uint8_t *scan, size_t ls, uint8_t *dst, size_t ld,
                                 uint64_t count, uint64_t big, uint64_t *written);
bool vive_prores_aw_alpha_samples(const uint8_t *src, size_t ls, uint8_t *dst, size_t ld,
                                  uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                                  uint64_t x, uint64_t y, uint64_t count, uint64_t field, uint64_t big);
bool vive_prores_aw_alpha(const uint8_t *src, size_t ls, uint8_t *dst, size_t ld,
                          uint64_t count, uint64_t big, uint64_t *written);
#endif
#endif
