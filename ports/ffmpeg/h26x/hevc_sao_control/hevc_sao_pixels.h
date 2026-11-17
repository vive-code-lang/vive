/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SAO_PIXELS_H
#define VIVE_HEVC_SAO_PIXELS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_sao_copy_width(uint64_t width, uint64_t alignment, uint64_t *bytes);
bool vive_hevc_sao_blit(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                        uint64_t source, uint64_t ss, uint64_t target, uint64_t ds,
                        uint64_t width, uint64_t height);
bool vive_hevc_sao_cache(const uint8_t *src, size_t src_len, uint8_t *horizontal,
                         size_t h_len, uint8_t *vertical, size_t v_len,
                         uint64_t source, uint64_t stride, uint64_t x, uint64_t y,
                         uint64_t width, uint64_t height, uint64_t plane_w, uint64_t plane_h,
                         uint64_t cx, uint64_t cy, uint64_t shift);
bool vive_hevc_sao_restore_pcm(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                               const uint8_t *pcm, size_t pcm_len, uint64_t source, uint64_t ss,
                               uint64_t target, uint64_t ds, uint64_t x0, uint64_t y0,
                               uint64_t width, uint64_t height, uint64_t pu_log, uint64_t map_width,
                               uint64_t hshift, uint64_t vshift, uint64_t shift, uint64_t bypass,
                               uint64_t pcm_enabled, uint64_t pcm_disabled);
#endif
#endif
