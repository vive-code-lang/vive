/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SCALED_FILTERS_H
#define VIVE_VVC_SCALED_FILTERS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
bool vive_vvc_scaled_predict(const uint8_t *src, size_t src_len,
                             const uint8_t *hf, size_t hf_len, const uint8_t *vf, size_t vf_len,
                             uint8_t *ring, size_t ring_len, uint8_t *dst, size_t dst_len,
                             uint64_t origin, uint64_t target, uint64_t ss, uint64_t ds, uint64_t x, uint64_t y,
                             uint64_t dx, uint64_t dy, uint64_t width, uint64_t height, uint64_t chroma,
                             uint64_t depth, uint64_t big, uint64_t pixels, uint64_t denom,
                             uint64_t weight, uint64_t offset);
#endif
