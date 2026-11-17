/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTRA_PREDICT_H
#define VIVE_VVC_INTRA_PREDICT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_intra_predict(uint64_t job, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                            uint64_t component, uint64_t cb_log, uint64_t hs, uint64_t vs,
                            uint64_t cu_width, uint64_t cu_height, uint64_t split, uint64_t luma_mode,
                            uint64_t chroma_mode, uint64_t chroma_mip, uint64_t reference, uint64_t bdpcm);
bool vive_vvc_intra_filter_edges(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                                 uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vvc_intra_combine(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_vip_mip_info(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vip_prepare(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t);
bool ff_vive_vip_mip(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_planar(uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_dc(uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_vert(uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_horz(uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_angular_v(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_angular_h(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vip_combine(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
