/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_FILTER_H
#define VIVE_HEVC_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_sao_band(const uint8_t *src, size_t srclen, uint8_t *dst, size_t dstlen,
                        const uint8_t *offsets, size_t offsetslen, uint64_t source, uint64_t target,
                        uint64_t src_pitch, uint64_t dst_pitch, uint64_t width, uint64_t height,
                        uint64_t depth, uint64_t big, uint64_t first);
bool vive_hevc_sao_edge(const uint8_t *src, size_t srclen, uint8_t *dst, size_t dstlen,
                        const uint8_t *offsets, size_t offsetslen, uint64_t source, uint64_t target,
                        uint64_t src_pitch, uint64_t dst_pitch, uint64_t width, uint64_t height,
                        uint64_t depth, uint64_t big, uint64_t direction);
bool vive_hevc_sao_restore(const uint8_t *src, size_t srclen, uint8_t *dst, size_t dstlen,
                           uint64_t source, uint64_t target, uint64_t src_pitch, uint64_t dst_pitch,
                           uint64_t width, uint64_t height, uint64_t depth, uint64_t big,
                           uint64_t direction, uint64_t delta, uint64_t flags);
bool vive_hevc_deblock(uint8_t *plane, size_t length, uint64_t origin, uint64_t across,
                       uint64_t along, uint64_t depth, uint64_t big, uint64_t beta,
                       uint64_t tc0, uint64_t tc1, uint64_t forbid_p, uint64_t forbid_q,
                       uint64_t luma);
#endif
#endif
