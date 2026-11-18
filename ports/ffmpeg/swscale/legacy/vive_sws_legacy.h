/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_LEGACY_H
#define VIVE_SWS_LEGACY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_sws_public_call(uint64_t, uint64_t, uint64_t *);
bool vive_sws_scale_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_slice_fits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_convert_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t *);
bool vive_sws_opaque_pixels(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t);
bool vive_sws_stash_rows(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_store_mosaic(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_worker_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *);
bool ff_vive_sws_image_traits(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                              uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_slice_stages(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_child_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_child_range(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_child_rows(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_slice_error(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_clear_dither(uint64_t);
bool ff_vive_sws_slice_palette(uint64_t);
bool ff_vive_sws_slice_scratch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_slice_direction(uint64_t, uint64_t);
bool ff_vive_sws_adjust_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_visible_planes(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_dispatch_rows(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *);
bool ff_vive_sws_finish_xyz(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_worker_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_run_worker(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
