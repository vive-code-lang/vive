/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MV_TEMPORAL_H
#define VIVE_VVC_MV_TEMPORAL_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_mv_clip(uint64_t x0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_vvc_mv_no_backward(uint64_t x0, uint64_t *result);
bool vive_vvc_mv_round(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_vvc_mv_scale(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result0, uint64_t *result1);
bool vive_vvc_mv_subblocks(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_vvc_mv_temporal(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result0, uint64_t *result1, uint64_t *result2);

bool ff_vive_vmt_picture(uint64_t job, uint64_t *poc, uint64_t *count0, uint64_t *count1, uint64_t *from_l0);
bool ff_vive_vmt_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *ctb, uint64_t *end_x, uint64_t *end_y);
bool ff_vive_vmt_colocated(uint64_t job, uint64_t *present, uint64_t *table, uint64_t *poc, uint64_t *enabled, uint64_t *sb_enabled, uint64_t *is_b);
bool ff_vive_vmt_current_ref(uint64_t job, uint64_t list, uint64_t idx, uint64_t *poc, uint64_t *longterm);
bool ff_vive_vmt_lookup(uint64_t job, uint64_t x, uint64_t y, uint64_t *handle, uint64_t *flags);
bool ff_vive_vmt_motion(uint64_t handle, uint64_t list, uint64_t *x, uint64_t *y, uint64_t *index);
bool ff_vive_vmt_reference(uint64_t job, uint64_t x, uint64_t y, uint64_t list, uint64_t idx, uint64_t *poc, uint64_t *longterm);
bool ff_vive_vmt_neighbour(uint64_t handle, uint64_t *field, uint64_t *flags);
bool ff_vive_vmt_grid(uint64_t handle, uint64_t nx, uint64_t ny);
bool ff_vive_vmt_store(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t flags, uint64_t ax, uint64_t ay, uint64_t bx, uint64_t by);
#endif
