/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTER_PREDICT_H
#define VIVE_VVC_INTER_PREDICT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_ciip_sides(uint64_t x, uint64_t y, uint64_t ctb_log, uint64_t left, uint64_t up, uint64_t *sides);
bool vive_vvc_inter_refs(uint64_t job, uint64_t flags, uint64_t *available, uint64_t *scaled);
bool vive_vvc_inter_regular(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t bdof,
                            uint64_t first, uint64_t flags, uint64_t chroma, uint64_t ciip, uint64_t lmcs);
bool vive_vvc_inter_blocks(uint64_t job);
bool vive_vvc_inter_ctu(uint64_t job, uint64_t raster_index);

bool ff_vive_vipm_reference(uint64_t handle, uint64_t list, uint64_t *found, uint64_t *scaled);
bool ff_vive_vipm_shift(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs);
bool ff_vive_vipm_plane(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t use_tmp);
bool ff_vive_vipm_one(uint64_t handle, uint64_t list, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vipm_one_scaled(uint64_t handle, uint64_t list, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vipm_both(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t bdof);
bool ff_vive_vipm_both_scaled(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vipm_neighbours(uint64_t handle, uint64_t *ctb, uint64_t *left, uint64_t *up, uint64_t *log, uint64_t *pitch);
bool ff_vive_vipm_grid(uint64_t handle, uint64_t index, uint64_t *flag);
bool ff_vive_vipm_intra(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t c);
bool ff_vive_vipm_map_inter(uint64_t handle, uint64_t w, uint64_t h);
bool ff_vive_vipm_blend(uint64_t handle, uint64_t w, uint64_t h, uint64_t weight);
bool ff_vive_vipm_geometry(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *nx, uint64_t *ny, uint64_t *ciip, uint64_t *dmvr, uint64_t *bdof, uint64_t *chroma, uint64_t *lmcs);
bool ff_vive_vipm_available(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vipm_motion(uint64_t handle, uint64_t x, uint64_t y, uint64_t *flags);
bool ff_vive_vipm_refine(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t before, uint64_t *after);
bool ff_vive_vipm_store(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vipm_first(uint64_t handle, uint64_t rs, uint64_t *cu);
bool ff_vive_vipm_select(uint64_t handle, uint64_t cursor, uint64_t *mode, uint64_t *tree);
bool ff_vive_vipm_kind(uint64_t handle, uint64_t *gpm, uint64_t *affine, uint64_t *ciip, uint64_t *lmcs);
bool ff_vive_vipm_next(uint64_t cursor, uint64_t *next);
bool ff_vive_vipm_geometric(uint64_t handle);
bool ff_vive_vipm_affine(uint64_t handle);
bool ff_vive_vipm_map_luma(uint64_t handle);
#endif
