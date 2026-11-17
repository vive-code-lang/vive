/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_ALF_CONTROL_H
#define VIVE_VVC_ALF_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_VVC_ALF_CONTROL_LOCAL
bool vive_vvc_alf_save_ctu(uint64_t job, uint64_t x, uint64_t y);
bool vive_vvc_alf_filter_ctu(uint64_t job, uint64_t x, uint64_t y);
bool vive_vvc_alf_chroma_limits(const uint8_t *indices, size_t length, uint8_t *clips, size_t bytes,
                                uint64_t depth, uint64_t big);
bool vive_vvc_alf_save_strip(const uint8_t *src, size_t slen, uint8_t *horizontal, size_t hlen,
        uint8_t *vertical, size_t vlen, uint64_t origin, uint64_t stride, uint64_t x, uint64_t y,
        uint64_t w, uint64_t h, uint64_t pw, uint64_t ph, uint64_t cx, uint64_t cy,
        uint64_t radius, uint64_t unit, uint64_t side);
bool vive_vvc_alf_pad(const uint8_t *src, size_t slen, const uint8_t *top, size_t tlen,
        const uint8_t *bottom, size_t blen, const uint8_t *left, size_t llen,
        const uint8_t *right, size_t rlen, uint8_t *dst, size_t dlen, uint64_t origin,
        uint64_t stride, uint64_t center, uint64_t pitch, uint64_t x, uint64_t y,
        uint64_t w, uint64_t h, uint64_t pw, uint64_t ph, uint64_t cx, uint64_t cy,
        uint64_t radius, uint64_t unit, uint64_t edges);

#endif

bool ff_vive_valf_picture(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *cols, uint64_t *rows,
                         uint64_t *log, uint64_t *size, uint64_t *chroma);
bool ff_vive_valf_shifts(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs);
bool ff_vive_valf_restrictions(uint64_t handle, uint64_t *tiles, uint64_t *slices,
                              uint64_t *subs, uint64_t *virtuals, uint64_t *flags);
bool ff_vive_valf_subpic(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *wm, uint64_t *hm);
bool ff_vive_valf_tile(uint64_t handle, uint64_t vertical, uint64_t pos, uint64_t *tile);
bool ff_vive_valf_slice(uint64_t handle, uint64_t rs, uint64_t *slice);
bool ff_vive_valf_boundary(uint64_t handle, uint64_t pos, uint64_t vertical, uint64_t *boundary);
bool ff_vive_valf_parameters(uint64_t handle, uint64_t rs, uint64_t *l, uint64_t *cb, uint64_t *cr,
                            uint64_t *cc_cb, uint64_t *cc_cr, uint64_t *set);
bool ff_vive_valf_bind(uint64_t handle, uint64_t c, uint64_t x, uint64_t y);
bool ff_vive_valf_save(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                      uint64_t cx, uint64_t cy, uint64_t side);
bool ff_vive_valf_pad(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                     uint64_t cx, uint64_t cy, uint64_t edges);
bool ff_vive_valf_fixed(uint64_t handle, uint64_t index);
bool ff_vive_valf_signalled(uint64_t handle, uint64_t index);
bool ff_vive_valf_classify(uint64_t handle, uint64_t w, uint64_t h, uint64_t vb);
bool ff_vive_valf_reconstruct_coeff(uint64_t handle, uint64_t blocks);
bool ff_vive_valf_luma(uint64_t handle, uint64_t w, uint64_t h, uint64_t vb);
bool ff_vive_valf_chroma(uint64_t handle, uint64_t c, uint64_t w, uint64_t h, uint64_t vb);
bool ff_vive_valf_cross_bank(uint64_t handle, uint64_t c, uint64_t *present);
bool ff_vive_valf_cross(uint64_t handle, uint64_t c, uint64_t i, uint64_t w, uint64_t h,
                       uint64_t hs, uint64_t vs, uint64_t vb);
#endif
