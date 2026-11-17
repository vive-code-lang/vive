/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_CCLM_H
#define VIVE_FFMPEG_VVC_CCLM_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vvc_cclm_requests(uint64_t x0, uint64_t y0, uint64_t width, uint64_t height, uint64_t hs, uint64_t vs,
                            uint64_t mode, uint64_t top, uint64_t left, uint64_t *x, uint64_t *y, uint64_t *w,
                            uint64_t *h, uint64_t *ask_top, uint64_t *ask_left);
bool vive_vvc_cclm_predict(const uint8_t *src, size_t src_bytes, uint8_t *cb, size_t cb_bytes, uint8_t *cr,
                           size_t cr_bytes, uint8_t *work, size_t work_bytes, uint64_t by, uint64_t bu,
                           uint64_t bv, uint64_t ys, uint64_t us, uint64_t vsx, uint64_t x0, uint64_t y0,
                           uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t hs, uint64_t vs,
                           uint64_t hs_cr, uint64_t vs_cr, uint64_t ctb_log, uint64_t top, uint64_t left,
                           uint64_t top_count, uint64_t left_count, uint64_t mode, uint64_t colocated,
                           uint64_t depth, uint64_t big);

#endif
