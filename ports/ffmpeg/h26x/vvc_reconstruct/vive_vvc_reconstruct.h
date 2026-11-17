/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_RECONSTRUCT_H
#define VIVE_VVC_RECONSTRUCT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_reconstruct_ctu(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_palette_scale(uint64_t, uint64_t, uint64_t *);

bool ff_vive_vrc_begin(uint64_t job, uint64_t rs, uint64_t *first, uint64_t *ctb, uint64_t *chroma, uint64_t *ibc);
bool ff_vive_vrc_neighbours(uint64_t job, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry, uint64_t rs);
bool ff_vive_vrc_rectangle(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool ff_vive_vrc_cu(uint64_t job, uint64_t handle, uint64_t *mode, uint64_t *tree, uint64_t *coded, uint64_t *ciip, uint64_t *first, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool ff_vive_vrc_next_cu(uint64_t handle, uint64_t *next);
bool ff_vive_vrc_tu(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool ff_vive_vrc_next_tu(uint64_t handle, uint64_t *next);
bool ff_vive_vrc_partitions(uint64_t handle, uint64_t *split, uint64_t *count, uint64_t *chroma_mode);
bool ff_vive_vrc_area_state(uint64_t job, uint64_t channel, uint64_t *index, uint64_t *capacity, uint64_t *hs, uint64_t *vs);
bool ff_vive_vrc_area(uint64_t job, uint64_t channel, uint64_t index, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vrc_available(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vrc_predict(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t component);
bool ff_vive_vrc_cclm(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vrc_inverse(uint64_t job, uint64_t handle, uint64_t channel);
bool ff_vive_vrc_ciip(uint64_t job, uint64_t *status);
bool ff_vive_vrc_free(uint64_t job, uint64_t rs);
bool ff_vive_vrc_layout(uint64_t job, uint64_t c, uint64_t *hs, uint64_t *vs, uint64_t *pixels, uint64_t *ctb, uint64_t *ring);
bool ff_vive_vrc_vector(uint64_t job, uint64_t *x, uint64_t *y);
bool ff_vive_vrc_transfer(uint64_t job, uint64_t c, uint64_t fill, uint64_t fx, uint64_t fy, uint64_t bx, uint64_t by, uint64_t stride, uint64_t width, uint64_t height);
bool ff_vive_vrc_palette_count(uint64_t handle, uint64_t *count);
bool ff_vive_vrc_palette_block(uint64_t handle, uint64_t i, uint64_t *c, uint64_t *w, uint64_t *h);
bool ff_vive_vrc_palette_copy(uint64_t job, uint64_t handle, uint64_t i, uint64_t c, uint64_t x, uint64_t y, uint64_t width, uint64_t height);
#endif
