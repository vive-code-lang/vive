/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ3_PREDICTION_H
#define VIVE_SVQ3_PREDICTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_svq3_next_mv(uint64_t job, uint64_t at, uint64_t *x, uint64_t *y);
bool ff_vive_svq3_put_mv(uint64_t job, uint64_t dir, uint64_t at, uint64_t x, uint64_t y);
bool ff_vive_svq3_predict_plane(uint64_t job, uint64_t dir, uint64_t avg, uint64_t third, uint64_t phase,
                                uint64_t plane, uint64_t block, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
                                uint64_t sx, uint64_t sy, uint64_t edge, uint64_t fw, uint64_t fh);
bool ff_vive_svq3_prefetch(uint64_t job, uint64_t mbx);
bool ff_vive_svq3_predict_block(uint64_t job, uint64_t plane, uint64_t index, uint64_t side,
                                uint64_t mode, uint64_t top_right);
bool ff_vive_svq3_residual_add(uint64_t job, uint8_t *coeffs, size_t, uint64_t plane, uint64_t index,
                               uint64_t qp, uint64_t dc);
bool ff_vive_svq3_residual_luma_dc(uint64_t job, uint8_t *coeffs, size_t, uint64_t qp);
bool ff_vive_svq3_residual_chroma_dc(uint64_t job, uint8_t *coeffs, size_t, uint64_t plane);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq3_motion(uint64_t job, const uint8_t *packet, size_t, const uint8_t *refs, size_t,
                      uint8_t *state, size_t, uint8_t *cache, size_t, uint64_t size, uint64_t mode,
                      uint64_t dir, uint64_t avg, uint64_t mbx, uint64_t mby, uint64_t pitch,
                      uint64_t fw, uint64_t fh, uint64_t offset, uint64_t period, uint64_t gray,
                      uint64_t big, uint64_t *invalid);
bool vive_svq3_project(uint64_t job, uint64_t dir, uint64_t avg, uint64_t third, uint64_t phase,
                       uint64_t w, uint64_t h, uint64_t x, uint64_t y, uint64_t mx, uint64_t my,
                       uint64_t fw, uint64_t fh, uint64_t gray);
bool vive_svq3_reconstruct(uint64_t job, const uint8_t *scan, size_t, const uint8_t *counts, size_t,
                           const uint8_t *modes, size_t, uint8_t *coefficients, size_t, uint64_t mbx,
                           uint64_t intra, uint64_t small, uint64_t chroma, uint64_t luma, uint64_t cbp,
                           uint64_t qp, uint64_t chroma_qp, uint64_t big);
#endif
#endif
