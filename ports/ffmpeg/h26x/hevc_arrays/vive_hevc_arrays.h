/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_ARRAYS_H
#define VIVE_HEVC_ARRAYS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_picture_geometry(uint64_t width, uint64_t height, uint64_t shift, uint64_t *cells,
                                uint64_t *bs_width, uint64_t *bs_height);
bool vive_hevc_release_arrays(uint64_t layer);
bool vive_hevc_activate_sps(uint64_t ctx, uint64_t layer, uint64_t sps);
bool ff_vive_harray_acquire(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_harray_activate(uint64_t, uint64_t);
bool ff_vive_harray_blocks(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_harray_boundaries(uint64_t, uint64_t, uint64_t);
bool ff_vive_harray_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_harray_forget_layer(uint64_t);
bool ff_vive_harray_forget_vps(uint64_t);
bool ff_vive_harray_release(uint64_t, uint64_t);
bool ff_vive_harray_retain(uint64_t, uint64_t, uint64_t);
bool ff_vive_harray_sao(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_harray_subsampling(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
