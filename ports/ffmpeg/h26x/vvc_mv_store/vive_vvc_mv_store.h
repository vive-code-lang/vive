/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MV_STORE_H
#define VIVE_VVC_MV_STORE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vms_scaled(uint64_t context, uint64_t list, uint64_t idx, uint64_t *scaled);
bool vive_vvc_mvf_affine(uint8_t *dst, size_t dst_size, uint8_t *cp0, size_t cp0_size, uint8_t *cp1,
                         size_t cp1_size, uint8_t *dp_x, size_t dp_x_size, uint8_t *dp_y, size_t dp_y_size,
                         uint8_t *prof, size_t prof_size, const uint8_t *source, size_t source_size,
                         const uint8_t *refs, size_t refs_size, uint64_t job, uint64_t x0, uint64_t y0,
                         uint64_t w, uint64_t h, uint64_t stride, uint64_t cb_stride, uint64_t cb_log,
                         uint64_t model, uint64_t flags, uint64_t half, uint64_t bcw, uint64_t nx,
                         uint64_t ny, uint64_t disabled, uint64_t big);
bool vive_vvc_mvf_fill(uint8_t *dst, size_t dst_size, const uint8_t *field, size_t field_size, uint64_t x,
                       uint64_t y, uint64_t w, uint64_t h, uint64_t stride, uint64_t big);
bool vive_vvc_mvf_gpm(uint8_t *dst, size_t dst_size, const uint8_t *candidates, size_t candidates_size,
                      uint64_t x0, uint64_t y0, uint64_t w, uint64_t h, uint64_t stride, uint64_t partition,
                      uint64_t big);
bool vive_vvc_mvf_intra(uint8_t *dst, size_t dst_size, uint64_t x0, uint64_t y0, uint64_t w, uint64_t h,
                        uint64_t stride, uint64_t flags, uint64_t ciip);
bool vive_vvc_mvf_store(uint8_t *dst, size_t dst_size, const uint8_t *controls, size_t controls_size,
                        const uint8_t *refs, size_t refs_size, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                        uint64_t stride, uint64_t flags, uint64_t half, uint64_t bcw, uint64_t big);
#endif
