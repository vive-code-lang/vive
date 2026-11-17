/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_FORMATS_H
#define VIVE_HEVC_FORMATS_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_hevc_format_order(uint8_t *dst, size_t size, uint64_t family, uint64_t capabilities,
                            uint64_t alpha, uint64_t *count, uint64_t *unsupported);
bool vive_hevc_alpha_video(uint64_t job, uint64_t *alpha);
bool vive_hevc_export_views(uint64_t job, uint64_t *status);
bool vive_hevc_select_format(uint64_t job, uint64_t *status);
bool vive_hevc_export_stream(uint64_t job);
bool vive_hevc_export_stream_sei(uint64_t job);
bool ff_vive_hfmt_alpha_note(uint64_t, uint64_t);
bool ff_vive_hfmt_alpha_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_basic(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_chroma(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_clear(uint64_t);
bool ff_vive_hfmt_clocks(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_colour(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_counts(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_extent(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_has_alpha(uint64_t, uint64_t *);
bool ff_vive_hfmt_known_transfer(uint64_t, uint64_t *);
bool ff_vive_hfmt_location(uint64_t, uint64_t);
bool ff_vive_hfmt_mask_note(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_masks(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_negotiate(uint64_t, uint64_t *);
bool ff_vive_hfmt_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hfmt_prepare(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hfmt_props(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_rate(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_requested(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hfmt_sei(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_set_format(uint64_t, uint64_t);
bool ff_vive_hfmt_set_id(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_set_pos(uint64_t, uint64_t, uint64_t);
bool ff_vive_hfmt_signal(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_transfer(uint64_t, uint64_t);
bool ff_vive_hfmt_view_error(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hfmt_view_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hfmt_views(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hfmt_warn_alpha(uint64_t);
#endif
