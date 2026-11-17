/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTRA_TRANSFORM_H
#define VIVE_VVC_INTRA_TRANSFORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "quant_decl.h"

bool ff_vive_it_info(uint64_t token, uint64_t i, uint64_t *component, uint64_t *coded);
bool ff_vive_it_state(uint64_t token, uint64_t i, uint64_t *skip, uint64_t *w, uint64_t *h,
                      uint64_t *mx, uint64_t *my, uint64_t *bdpcm, uint64_t *lfnst);
bool ff_vive_it_modes(uint64_t token, uint64_t *isp, uint64_t *lfnst, uint64_t *sbt, uint64_t *horizontal,
                      uint64_t *position, uint64_t *mip, uint64_t *pred, uint64_t *mts,
                      uint64_t *luma_mode, uint64_t *chroma_mode);
bool ff_vive_it_mts(uint64_t token, uint64_t *enabled, uint64_t *explicit_intra);
bool ff_vive_it_use_lmcs(uint64_t token, uint64_t *enabled);
bool ff_vive_it_chroma(uint64_t token, uint64_t *scale, uint64_t *sign);
bool ff_vive_it_bdpcm(uint64_t token, uint64_t index, uint64_t vertical);
bool ff_vive_it_scan(uint64_t token, uint64_t index, uint64_t x, uint64_t y);
bool ff_vive_it_transform(uint64_t token, uint64_t index, uint64_t hor, uint64_t vert, uint64_t dct);
bool ff_vive_it_line(uint64_t token, uint8_t *coeffs, size_t bytes, uint64_t kind, uint64_t slot,
                     uint64_t first, uint64_t stride, uint64_t nonzero);
bool ff_vive_it_joint(uint64_t token, uint64_t first, uint64_t second, uint64_t w, uint64_t h,
                      uint64_t sign, uint64_t shift);
bool ff_vive_it_lmcs(uint64_t token, uint64_t index, uint64_t w, uint64_t h);
bool ff_vive_it_act(uint64_t token);
bool ff_vive_it_plane(uint64_t token, uint64_t index, uint64_t *x, uint64_t *y, uint64_t *hs,
                      uint64_t *vs, uint64_t *pixel_shift, uint64_t *stride);
bool ff_vive_it_add(uint64_t token, uint64_t index, uint64_t offset);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_it_unit(uint64_t job, uint64_t target, uint64_t count, uint64_t act, uint64_t joint,
                      uint64_t coded_cb, uint64_t coded_cr, uint64_t first_component, uint64_t dct,
                      uint64_t dst, uint64_t dct8, uint64_t no_split, uint64_t intra, uint64_t vertical_mode);
bool vive_vvc_it_inverse(uint64_t job, uint8_t *coeffs, size_t bytes, uint64_t width, uint64_t height,
                         uint64_t log_w, uint64_t log_h, uint64_t max_x, uint64_t max_y,
                         uint64_t hor, uint64_t vert, uint64_t dct, uint64_t precision, uint64_t depth, uint64_t big);
#endif
#endif
