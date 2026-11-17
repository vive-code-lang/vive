/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_INTRA_H
#define VIVE_HEVC_INTRA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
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
                     uint64_t mv_size, uint64_t flag_off, uint64_t chroma, uint64_t flags,
                     uint64_t constrained, uint64_t mode, uint64_t format, uint64_t disabled,
                     uint64_t strong);
#endif
#endif
