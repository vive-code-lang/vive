/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_PIXEL_DSP_H
#define VIVE_AVC_PIXEL_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_deblock_edge(uint8_t *pixels, size_t bytes, uint64_t origin,
                           uint64_t across, uint64_t along, uint64_t depth, uint64_t big,
                           uint64_t alpha, uint64_t beta, uint64_t limits,
                           uint64_t lanes, uint64_t luma, uint64_t intra);
bool vive_avc_deblock_words(uint8_t *pixels, size_t bytes, uint64_t origin, uint64_t across,
                           uint64_t along, uint64_t lanes, uint64_t alpha, uint64_t beta,
                           uint64_t limits, uint64_t big, uint64_t conditional, uint64_t luma);
bool vive_avc_weight_block(uint8_t *dst, size_t bytes, uint64_t origin, uint64_t stride,
                           uint64_t width, uint64_t height, uint64_t depth, uint64_t big,
                           uint64_t denom, uint64_t weight, uint64_t offset);
bool vive_avc_biweight_block(const uint8_t *prefix, size_t before, const uint8_t *suffix, size_t after,
                             uint8_t *dst, size_t bytes, uint64_t middle, uint64_t shared,
                             uint64_t origin, uint64_t stride, uint64_t width, uint64_t height,
                             uint64_t depth, uint64_t big, uint64_t denom, uint64_t wd,
                             uint64_t ws, uint64_t offset);
#endif
#endif
