/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_LMCS_H
#define VIVE_VVC_LMCS_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool ff_vive_lmcs_neighbours(uint64_t, uint64_t, uint64_t, uint64_t *,uint64_t *);
bool ff_vive_lmcs_filter_block(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_lmcs_filter_ctu(uint64_t job,uint64_t enabled,uint64_t x,uint64_t y,
                              uint64_t width,uint64_t height,uint64_t ctb);
bool vive_vvc_lmcs_tables(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,
                          uint8_t *,size_t,uint64_t bits,uint64_t present,uint64_t first,
                          uint64_t last_delta,uint64_t abs_cr,uint64_t sign_cr,uint64_t big,
                          uint64_t min_at,uint64_t max_at,uint64_t pivot_at,uint64_t coeff_at,
                          uint64_t forward_at,uint64_t inverse_at,uint64_t invalid,
                          uint64_t unsupported,uint64_t *status);
bool vive_vvc_lmcs_luma(uint8_t *,size_t,const uint8_t *,size_t,uint64_t origin,uint64_t stride,
                        uint64_t w,uint64_t h,uint64_t depth,uint64_t big);
bool vive_vvc_lmcs_chroma(uint64_t job,const uint8_t *,size_t,const uint8_t *,size_t,
                         const uint8_t *,size_t,uint8_t *,size_t,uint64_t origin,uint64_t stride,
                         uint64_t width,uint64_t height,uint64_t ctb,uint64_t x,uint64_t y,
                         uint64_t prev_x,uint64_t prev_y,uint64_t old,uint64_t first,uint64_t last,
                         uint64_t depth,uint64_t big,uint64_t *scale,uint64_t *px,uint64_t *py);
#endif
#endif
