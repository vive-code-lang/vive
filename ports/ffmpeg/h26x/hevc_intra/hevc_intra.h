/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_INTRA_H
#define VIVE_HEVC_INTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_intra_format(uint64_t depth, uint64_t *table);
bool vive_hevc_intra_frame_window(uint64_t width, uint64_t height, uint64_t hs, uint64_t vs, uint64_t depth,
                                  uint64_t x, uint64_t y, uint64_t stride, uint64_t pu_w, uint64_t pu_h,
                                  uint64_t mask, uint64_t *rewind, uint64_t *span, uint64_t *origin,
                                  uint64_t *motion, uint64_t *zscan);
bool vive_hevc_intra_pixel_window(uint64_t pitch, uint64_t log_size, uint64_t depth, uint64_t mode,
                                  uint64_t *origin, uint64_t *span, uint64_t *stride, uint64_t *back,
                                  uint64_t *reference, uint64_t *bias);
bool vive_hevc_intra_predict(const uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t origin, uint64_t stride,
                             uint64_t log_size, uint64_t depth, uint64_t big,
                             uint64_t mode, uint64_t chroma, uint64_t bias);
bool vive_hevc_intra(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     const uint8_t *, size_t, const uint8_t *, size_t,
                     uint64_t origin, uint64_t stride, uint64_t x, uint64_t y,
                     uint64_t width, uint64_t height, uint64_t hs, uint64_t vs,
                     uint64_t log_size, uint64_t depth, uint64_t big, uint64_t log_tb,
                     uint64_t mask, uint64_t log_pu, uint64_t pu_w, uint64_t pu_h,
                     uint64_t mv_size, uint64_t flag_off, uint64_t chroma, uint64_t bl, uint64_t l,
                     uint64_t ul, uint64_t up, uint64_t ur, uint64_t constrained,
                     uint64_t luma_mode, uint64_t chroma_mode, uint64_t format, uint64_t disabled,
                     uint64_t strong);
#endif
#endif
