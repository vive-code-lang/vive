/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_SAO_CONTROL_H
#define VIVE_HEVC_SAO_CONTROL_H
#include <stdbool.h>
#include <stdint.h>
#include "hevc_sao_pixels.h"
bool vive_hevc_sao_ctb(uint64_t job, uint64_t xpos, uint64_t ypos);

bool ff_vive_sao_geometry(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *columns,
                          uint64_t *rows, uint64_t *log2_ctb, uint64_t *chroma, uint64_t *shift,
                          uint64_t *max_pb, uint64_t *padding);
bool ff_vive_sao_restrictions(uint64_t handle, uint64_t rs, uint64_t *cross, uint64_t *tiles,
                              uint64_t *cross_tile, uint64_t *bypass, uint64_t *pcm, uint64_t *unfiltered);
bool ff_vive_sao_slice_address(uint64_t handle, uint64_t rs, uint64_t *value);
bool ff_vive_sao_tile_id(uint64_t handle, uint64_t rs, uint64_t *value);
bool ff_vive_sao_plane(uint64_t handle, uint64_t rs, uint64_t channel,
                       uint64_t *kind, uint64_t *hx, uint64_t *vy, uint64_t *pitch);
bool ff_vive_sao_applied(uint64_t handle, uint64_t rs, uint64_t *applied);
bool ff_vive_sao_mark_applied(uint64_t handle);
bool ff_vive_sao_copy_span(uint64_t handle, uint64_t dst, uint64_t kind, uint64_t src, uint64_t size);
bool ff_vive_sao_copy_column(uint64_t handle, uint64_t dst, uint64_t pitch, uint64_t src,
                             uint64_t unit, uint64_t h);
bool ff_vive_sao_copy_frame(uint64_t handle, uint64_t dst, uint64_t ds, uint64_t src,
                            uint64_t ss, uint64_t width, uint64_t h);
bool ff_vive_sao_save_edges(uint64_t handle, uint64_t at, uint64_t stride, uint64_t x,
                            uint64_t y, uint64_t w, uint64_t h, uint64_t cx, uint64_t cy);
bool ff_vive_sao_restore_pcm(uint64_t handle, uint64_t at, uint64_t stride, uint64_t scratch,
                             uint64_t pitch, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_sao_band_dispatch(uint64_t handle, uint64_t slot, uint64_t at, uint64_t stride,
                               uint64_t kind, uint64_t input, uint64_t pitch, uint64_t w, uint64_t h);
bool ff_vive_sao_edge_dispatch(uint64_t handle, uint64_t slot, uint64_t at, uint64_t stride,
                               uint64_t scratch, uint64_t w, uint64_t h);
bool ff_vive_sao_restore_dispatch(uint64_t handle, uint64_t mode, uint64_t flags,
                                  uint64_t at, uint64_t stride, uint64_t scratch,
                                  uint64_t pitch, uint64_t w, uint64_t h);
#endif
