/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_GET_BUFFER_H
#define VIVE_AVCODEC_GET_BUFFER_H
#include <stdbool.h>
#include <stdint.h>

bool vive_gb_get(uint64_t, uint64_t, uint64_t *);
bool vive_gb_dispose(uint64_t, uint64_t *);
bool vive_gb_width(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

/* Host projections used by the checked workers. */
bool ff_vive_gb_aligned(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gb_audio_extra(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_audio_fixed(uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_audio_planes(uint64_t, uint64_t *);
bool ff_vive_gb_audio_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_buffer_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gb_cache(uint64_t, uint64_t *);
bool ff_vive_gb_cache_store(uint64_t, uint64_t);
bool ff_vive_gb_clear_plane(uint64_t, uint64_t);
bool ff_vive_gb_clear_views(uint64_t);
bool ff_vive_gb_coded_dimensions(uint64_t, uint64_t);
bool ff_vive_gb_create_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_gb_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_gb_error(uint64_t, uint64_t *);
bool ff_vive_gb_extra_count(uint64_t, uint64_t *);
bool ff_vive_gb_fail_frame(uint64_t);
bool ff_vive_gb_fixed_planes(uint64_t *);
bool ff_vive_gb_frame_line(uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_free_views(uint64_t);
bool ff_vive_gb_get_ref(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gb_hw(uint64_t, uint64_t *);
bool ff_vive_gb_hw_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gb_hw_pool_size(uint64_t, uint64_t *);
bool ff_vive_gb_hw_warned(uint64_t, uint64_t *);
bool ff_vive_gb_inline_data(uint64_t);
bool ff_vive_gb_line_plan(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gb_log_occupied(uint64_t);
bool ff_vive_gb_mark_warned(uint64_t);
bool ff_vive_gb_new_refs(uint64_t, uint64_t *);
bool ff_vive_gb_new_views(uint64_t, uint64_t *);
bool ff_vive_gb_nomem(uint64_t *);
bool ff_vive_gb_occupied(uint64_t, uint64_t, uint64_t *);
bool ff_vive_gb_planar(uint64_t, uint64_t *);
bool ff_vive_gb_pool_drop(uint64_t);
bool ff_vive_gb_pool_new(uint64_t *);
bool ff_vive_gb_pool_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_gb_publish_extra(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_sample_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_gb_sizes(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_gb_terminate_plane(uint64_t, uint64_t);
bool ff_vive_gb_trace(uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_video_fixed(uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_video_padding(uint64_t *);
bool ff_vive_gb_video_shape(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_gb_warn_hw_formats(uint64_t, uint64_t);
bool ff_vive_gb_warn_hw_size(uint64_t, uint64_t);
#endif
