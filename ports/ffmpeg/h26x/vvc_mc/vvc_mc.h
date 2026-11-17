/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MC_H
#define VIVE_VVC_MC_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vmc_block(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *component,
    uint64_t *hs, uint64_t *vs, uint64_t *half, uint64_t *wrap, uint64_t *affine);
bool ff_vmc_vector(uint64_t job, uint64_t list, uint64_t original, uint64_t *x, uint64_t *y);
bool ff_vmc_scaled_position(uint64_t job, uint64_t list, uint64_t *x, uint64_t *y, uint64_t *dx,
    uint64_t *dy, uint64_t *scale_x, uint64_t *scale_y);
bool ff_vmc_edge(uint64_t job, uint64_t list, uint64_t anchor_x, uint64_t anchor_y, uint64_t x,
    uint64_t y, uint64_t w, uint64_t h, uint64_t wrap, uint64_t chroma, uint64_t before, uint64_t after);
bool ff_vmc_luma_filters(uint64_t job, uint64_t slot, uint64_t horizontal, uint64_t mx, uint64_t vertical,
    uint64_t my, uint64_t fractional_x, uint64_t fractional_y);
bool ff_vmc_chroma_filters(uint64_t job, uint64_t slot, uint64_t horizontal, uint64_t mx,
    uint64_t vertical, uint64_t my, uint64_t fractional_x, uint64_t fractional_y);
bool ff_vmc_weighting(uint64_t job, uint64_t *slice, uint64_t *uni, uint64_t *bi, uint64_t *picture,
    uint64_t *bcw, uint64_t *ciip);
bool ff_vmc_weight(uint64_t job, uint64_t list, uint64_t picture, uint64_t *denom, uint64_t *value,
    uint64_t *offset);
bool ff_vmc_put(uint64_t job, uint64_t target, uint64_t padded, uint64_t w, uint64_t h);
bool ff_vmc_put_uni(uint64_t job);
bool ff_vmc_put_uni_w(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset);
bool ff_vmc_put_scaled(uint64_t job, uint64_t target);
bool ff_vmc_put_uni_scaled(uint64_t job);
bool ff_vmc_put_uni_w_scaled(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset);
bool ff_vmc_fetch_prof(uint64_t job, uint64_t target, uint64_t mx, uint64_t my);
bool ff_vmc_apply_prof(uint64_t job, uint64_t list, uint64_t target);
bool ff_vmc_apply_prof_uni(uint64_t job);
bool ff_vmc_apply_prof_uni_w(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset);
bool ff_vmc_fetch_bdof(uint64_t job, uint64_t target, uint64_t mx, uint64_t my);
bool ff_vmc_apply_bdof(uint64_t job);
bool ff_vmc_average(uint64_t job);
bool ff_vmc_weighted_average(uint64_t job, uint64_t denom, uint64_t left, uint64_t right,
    uint64_t offset);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_mc_window(uint64_t pos, uint64_t step, uint64_t length, uint64_t *first, uint64_t *count);
bool vive_vvc_mc_raw(uint64_t job, uint64_t scaled, uint64_t gpm);
bool vive_vvc_mc_single(uint64_t job, uint64_t pred_flag, uint64_t scaled, uint64_t affine, uint64_t prof);
bool vive_vvc_mc_pair(uint64_t job, uint64_t scaled0, uint64_t scaled1, uint64_t gpm, uint64_t affine,
                      uint64_t prof0, uint64_t prof1, uint64_t bdof, uint64_t clip, uint64_t dmvr);
#endif
#endif
