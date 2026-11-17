/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_DEBLOCK_CONTROL_H
#define VIVE_HEVC_DEBLOCK_CONTROL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_predict_qp(const uint8_t *qps, size_t size, uint64_t x, uint64_t y,
                          uint64_t ctb, uint64_t group_depth, uint64_t cb, uint64_t stride,
                          uint64_t first, uint64_t coded, uint64_t slice, uint64_t previous,
                          uint64_t delta, uint64_t qp_offset, uint64_t *next_first, uint64_t *qp);
bool vive_hevc_deblock_ctb(const uint8_t *horizontal, size_t nh, const uint8_t *vertical, size_t nv,
                           const uint8_t *qp, size_t nq, const uint8_t *pcm, size_t np,
                           uint64_t job, uint64_t x, uint64_t y);
bool vive_hevc_boundary_strengths(uint64_t tab, uint64_t frame, uint64_t refs,
                                  const uint8_t *cbf, size_t nc, uint8_t *horizontal, size_t nh,
                                  uint8_t *vertical, size_t nv, uint64_t x, uint64_t y,
                                  uint64_t log_size, uint64_t log_pu, uint64_t log_tu,
                                  uint64_t log_ctb, uint64_t pu_width, uint64_t tu_width,
                                  uint64_t bs_width, uint64_t flags, uint64_t slice, uint64_t tile);

/* The checked workers use these typed FFmpeg accessors. */
bool ff_vive_hdb_frame(uint64_t ref, uint64_t *width, uint64_t *height, uint64_t *log_ctb,
                       uint64_t *ctb_stride, uint64_t *bs_stride, uint64_t *format,
                       uint64_t *pcm_enabled, uint64_t *pcm_disabled, uint64_t *bypass);
bool ff_vive_hdb_maps(uint64_t ref, uint64_t *log_cb, uint64_t *cb_stride, uint64_t *log_pu,
                      uint64_t *pu_width, uint64_t *pu_height);
bool ff_vive_hdb_offsets(uint64_t ref, uint64_t index, uint64_t *tc, uint64_t *beta);
bool ff_vive_hdb_chroma(uint64_t ref, uint64_t plane, uint64_t *hs, uint64_t *vs, uint64_t *offset);
bool ff_vive_hdb_filter(uint64_t ref, uint64_t plane, uint64_t horizontal, uint64_t masked,
                        uint64_t x, uint64_t y, uint64_t beta, uint64_t tc0, uint64_t tc1,
                        uint64_t masks_p, uint64_t masks_q);
bool ff_vive_hbs_pred(uint64_t tab, uint64_t index, uint64_t *flags);
bool ff_vive_hbs_motion(uint64_t tab, uint64_t index, uint64_t refs, uint64_t list,
                        uint64_t *picture, uint64_t *x, uint64_t *y);
bool ff_vive_hbs_refs(uint64_t frame, uint64_t x, uint64_t y, uint64_t *refs);
#endif
