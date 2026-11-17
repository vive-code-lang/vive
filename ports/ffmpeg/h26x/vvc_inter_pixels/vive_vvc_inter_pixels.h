/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_INTER_PIXELS_H
#define VIVE_FFMPEG_VVC_INTER_PIXELS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_vvc_inter_blend(uint8_t *dst, size_t dst_bytes, const uint8_t *p, size_t p_bytes, const uint8_t *q,
                          size_t q_bytes, const uint8_t *weights, size_t weights_bytes, uint64_t origin,
                          uint64_t stride, uint64_t mask_at, uint64_t step_x, uint64_t step_y, uint64_t w,
                          uint64_t h, uint64_t pitch, uint64_t depth, uint64_t big, uint64_t denom, uint64_t w0,
                          uint64_t w1, uint64_t off, uint64_t masked);
bool vive_vvc_inter_ciip(uint8_t *dst, size_t dst_bytes, const uint8_t *src, size_t src_bytes, uint64_t origin,
                         uint64_t stride, uint64_t source, uint64_t pitch, uint64_t w, uint64_t h,
                         uint64_t depth, uint64_t big, uint64_t intra);
bool vive_vvc_inter_fetch(uint8_t *dst, size_t dst_bytes, const uint8_t *src, size_t src_bytes, uint64_t w,
                          uint64_t h, uint64_t pitch, uint64_t stride, uint64_t origin, uint64_t depth,
                          uint64_t big);
bool vive_vvc_inter_prof(uint8_t *values, size_t values_bytes, const uint8_t *src, size_t src_bytes,
                         const uint8_t *mx, size_t mx_bytes, const uint8_t *my, size_t my_bytes, uint64_t origin,
                         uint64_t pitch, uint64_t w, uint64_t h, uint64_t depth, uint64_t big);
bool vive_vvc_inter_prof_put(uint8_t *dst, size_t dst_bytes, const uint8_t *values, size_t values_bytes,
                             uint64_t origin, uint64_t stride, uint64_t w, uint64_t h, uint64_t depth,
                             uint64_t big, uint64_t kind, uint64_t denom, uint64_t weight, uint64_t offset);
bool vive_vvc_inter_bdof(uint8_t *dst, size_t dst_bytes, uint8_t *grad, size_t grad_bytes, const uint8_t *p,
                         size_t p_bytes, const uint8_t *q, size_t q_bytes, uint64_t origin, uint64_t stride,
                         uint64_t source, uint64_t pitch, uint64_t w, uint64_t h, uint64_t depth, uint64_t big);
bool vive_vvc_dmvr(uint8_t *dst, size_t dst_bytes, const uint8_t *src, size_t src_bytes, uint64_t w, uint64_t h,
                   uint64_t stride, uint64_t origin, uint64_t pitch, uint64_t depth, uint64_t big, uint64_t mx,
                   uint64_t my, uint64_t horizontal, uint64_t vertical);
bool vive_vvc_dmvr_sad(const uint8_t *src0, size_t src0_bytes, const uint8_t *src1, size_t src1_bytes,
                       uint64_t w, uint64_t h, uint64_t pitch, uint64_t dx, uint64_t dy, uint64_t big,
                       uint64_t *result);

#endif
