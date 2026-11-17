/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_MC_H
#define VIVE_HEVC_MC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_predict(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                       uint64_t depth, uint64_t big, uint64_t taps, uint64_t mx, uint64_t my);
bool vive_hevc_compose(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                       uint64_t depth, uint64_t big, uint64_t mode, uint64_t denom,
                       uint64_t w0, uint64_t w1, uint64_t o0, uint64_t o1);
#endif
#endif
