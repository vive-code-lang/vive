/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_SLICE_H
#define VIVE_EVC_SLICE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_evc_slice_header(const uint8_t *src, size_t n, uint8_t *deltas, size_t capacity,
                           uint64_t start, uint64_t cap, uint64_t job, uint64_t idr, uint64_t big,
                           uint64_t *next, uint64_t *invalid);
bool vive_evc_slice_poc(uint64_t explicit_poc, uint64_t lsb_minus4, uint64_t group_log, uint64_t idr,
                        uint64_t tid, uint64_t lsb, uint64_t current, uint64_t previous, uint64_t offset,
                        uint64_t *picture, uint64_t *reference, uint64_t *doc, uint64_t *invalid);
bool ff_vive_evcs_parameters(uint64_t job, uint64_t id, uint64_t *present, uint64_t *single,
                             uint64_t *arbitrary, uint64_t *tile_width, uint64_t *mmvd, uint64_t *alf,
                             uint64_t *chroma, uint64_t *explicit_poc, uint64_t *poc_width);
bool ff_vive_evcs_clear(uint64_t job, uint64_t id);
bool ff_vive_evcs_tiles(uint64_t job, uint64_t single, uint64_t first, uint64_t arbitrary,
                        uint64_t last, uint64_t remaining);
bool ff_vive_evcs_picture(uint64_t job, uint64_t kind, uint64_t prior, uint64_t mmvd, uint64_t lsb);
bool ff_vive_evcs_alf(uint64_t job, uint64_t enabled, uint64_t luma, uint64_t map, uint64_t components,
                      uint64_t cb, uint64_t cb_map, uint64_t cr, uint64_t cr_map);
#endif
