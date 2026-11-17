/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SAO_PIXELS_H
#define VIVE_VVC_SAO_PIXELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_sao_blit(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                       uint64_t source, uint64_t ss, uint64_t target, uint64_t ds, uint64_t width, uint64_t height);
bool vive_vvc_sao_cache(const uint8_t *src, size_t src_len, uint8_t *horizontal, size_t h_len,
                        uint8_t *vertical, size_t v_len, uint64_t source, uint64_t stride, uint64_t x, uint64_t y,
                        uint64_t width, uint64_t height, uint64_t plane_w, uint64_t plane_h,
                        uint64_t cx, uint64_t cy, uint64_t shift, uint64_t top);
bool vive_vvc_sao_extend(const uint8_t *src, size_t src_len, const uint8_t *horizontal, size_t h_len,
                         const uint8_t *vertical, size_t v_len, uint8_t *dst, size_t dst_len,
                         uint64_t source, uint64_t ss, uint64_t target, uint64_t ds, uint64_t x, uint64_t y,
                         uint64_t width, uint64_t height, uint64_t plane_w, uint64_t plane_h,
                         uint64_t cx, uint64_t cy, uint64_t shift, uint64_t borders);
bool vive_vvc_sao_restore_vb(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                             uint64_t source, uint64_t ss, uint64_t target, uint64_t ds, uint64_t width,
                             uint64_t height, uint64_t position, uint64_t shift, uint64_t vertical);
#endif
#endif
