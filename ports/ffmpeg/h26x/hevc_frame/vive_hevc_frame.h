/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_FRAME_H
#define VIVE_FFMPEG_HEVC_FRAME_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_hevc_frame_fill(uint8_t *p0, size_t n0, uint64_t x1);
bool vive_hevc_frame_start(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);

bool ff_vive_hstart_alloc_grain(uint64_t, uint64_t *);
bool ff_vive_hstart_alpha(uint64_t, uint64_t *);
bool ff_vive_hstart_base_sps(uint64_t, uint64_t *);
bool ff_vive_hstart_begin(uint64_t, uint64_t *);
bool ff_vive_hstart_choose_format(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_clear_current(uint64_t, uint64_t);
bool ff_vive_hstart_clear_refs(uint64_t);
bool ff_vive_hstart_column(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hstart_delivery(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_discard(uint64_t, uint64_t *);
bool ff_vive_hstart_error(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_export_params(uint64_t, uint64_t);
bool ff_vive_hstart_export_sei(uint64_t, uint64_t *);
bool ff_vive_hstart_failed_rps(uint64_t);
bool ff_vive_hstart_fill(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hstart_find_setup(uint64_t, uint64_t *);
bool ff_vive_hstart_finish(uint64_t);
bool ff_vive_hstart_format(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_grain(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_grain_flag(uint64_t, uint64_t);
bool ff_vive_hstart_grain_shape(uint64_t);
bool ff_vive_hstart_grain_warning(uint64_t);
bool ff_vive_hstart_h274(uint64_t, uint64_t *);
bool ff_vive_hstart_hardware(uint64_t, uint64_t *);
bool ff_vive_hstart_initial(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_irap(uint64_t, uint64_t);
bool ff_vive_hstart_key(uint64_t, uint64_t);
bool ff_vive_hstart_layer_frame(uint64_t, uint64_t *);
bool ff_vive_hstart_layer_sps(uint64_t, uint64_t *);
bool ff_vive_hstart_map_sizes(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_metadata(uint64_t, uint64_t *);
bool ff_vive_hstart_needs_grain(uint64_t, uint64_t *);
bool ff_vive_hstart_new_ref(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_picture_size(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_picture_type(uint64_t, uint64_t);
bool ff_vive_hstart_props(uint64_t, uint64_t *);
bool ff_vive_hstart_ranges(uint64_t *, uint64_t *);
bool ff_vive_hstart_recovery(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hstart_retain_pps(uint64_t, uint64_t);
bool ff_vive_hstart_rps(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_selected(uint64_t, uint64_t *);
bool ff_vive_hstart_set_recovery(uint64_t, uint64_t);
bool ff_vive_hstart_set_sps(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hstart_setup_index(uint64_t, uint64_t *);
bool ff_vive_hstart_slice(uint64_t, uint64_t *);
bool ff_vive_hstart_store_setup(uint64_t, uint64_t);
bool ff_vive_hstart_tid0(uint64_t, uint64_t);
bool ff_vive_hstart_tile_end(uint64_t, uint64_t);
bool ff_vive_hstart_tiles(uint64_t, uint64_t *);
bool ff_vive_hstart_unref(uint64_t);
#endif
