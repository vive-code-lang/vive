/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MV_AFFINE_H
#define VIVE_VVC_MV_AFFINE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_affine_mvp(uint64_t, uint64_t);
bool vive_vvc_affine_subblock(uint64_t, uint64_t);
bool vive_vvc_affine_corner(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_affine_from_neighbour(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_affine_construct(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

bool ff_vive_aff_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *ctb, uint64_t *shift, uint64_t *cb_pitch, uint64_t *pu_pitch);
bool ff_vive_aff_model(uint64_t job, uint64_t cell, uint64_t *model);
bool ff_vive_aff_rectangle(uint64_t job, uint64_t cell, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool ff_vive_aff_field(uint64_t job, uint64_t cell, uint64_t *field);
bool ff_vive_aff_header(uint64_t handle, uint64_t *flags, uint64_t *ref0, uint64_t *ref1, uint64_t *weight);
bool ff_vive_aff_vector(uint64_t handle, uint64_t list, uint64_t *vector);
bool ff_vive_aff_control(uint64_t job, uint64_t list, uint64_t cell, uint64_t corner, uint64_t *vector);
bool ff_vive_aff_poc(uint64_t job, uint64_t list, uint64_t reference, uint64_t *poc);
bool ff_vive_aff_step(uint64_t job, uint64_t index, uint64_t merge, uint64_t *avail, uint64_t *x, uint64_t *y);
bool ff_vive_aff_order(uint64_t ids, uint64_t i, uint64_t *id);
bool ff_vive_aff_put(uint64_t dest, uint64_t i, uint64_t vector);
bool ff_vive_aff_get(uint64_t dest, uint64_t i, uint64_t *vector);
bool ff_vive_aff_dest(uint64_t job, uint64_t list, uint64_t *dest);
bool ff_vive_aff_set_ref(uint64_t job, uint64_t list, uint64_t reference);
bool ff_vive_aff_set_model(uint64_t job, uint64_t model);
bool ff_vive_aff_set_weight(uint64_t job, uint64_t weight);
bool ff_vive_aff_set_flags(uint64_t job, uint64_t flags);
bool ff_vive_aff_neighbours(uint64_t job);
bool ff_vive_aff_begin(uint64_t job);
bool ff_vive_aff_settings(uint64_t job, uint64_t *affine, uint64_t *six, uint64_t *temporal, uint64_t *b);
bool ff_vive_aff_bind_grid(uint64_t job, uint64_t x, uint64_t y);
bool ff_vive_aff_mark_affine(uint64_t job);
bool ff_vive_aff_temporal(uint64_t job, uint64_t list, uint64_t ref, uint64_t mvp, uint64_t *found, uint64_t *vector);
bool ff_vive_aff_temp_field(uint64_t job, uint64_t mask, uint64_t a, uint64_t b, uint64_t *field);
bool ff_vive_aff_target(uint64_t job, uint64_t list, uint64_t *target);
bool ff_vive_aff_read_info(uint64_t job, uint64_t *flags, uint64_t *model, uint64_t *r0, uint64_t *r1);
bool ff_vive_aff_reset(uint64_t job);
bool ff_vive_aff_temporal_subblock(uint64_t job, uint64_t *found);
bool ff_vive_aff_finish_subblocks(uint64_t job);
#endif
