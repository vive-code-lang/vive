/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_THREADS_H
#define VIVE_FFMPEG_HEVC_THREADS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_hevc_thread_views_equal(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t *result);
bool vive_hevc_thread_close(uint64_t x0);
bool vive_hevc_thread_flush(uint64_t x0, uint64_t x1);
bool vive_hevc_thread_init(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_hevc_thread_update(uint64_t x0, uint64_t x1, uint64_t *result);

bool ff_vive_hthread_active_sps(uint64_t, uint64_t *);
bool ff_vive_hthread_allocate_displays(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hthread_allocate_fifo(uint64_t);
bool ff_vive_hthread_allocate_grain(uint64_t);
bool ff_vive_hthread_allocate_local(uint64_t);
bool ff_vive_hthread_allocate_md5(uint64_t);
bool ff_vive_hthread_begin(uint64_t);
bool ff_vive_hthread_bind(uint64_t, uint64_t);
bool ff_vive_hthread_can_flush_hardware(uint64_t, uint64_t *);
bool ff_vive_hthread_change_sps(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_clear_pps(uint64_t);
bool ff_vive_hthread_close_dovi(uint64_t);
bool ff_vive_hthread_coded_dovi(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_hthread_common_sei(uint64_t, uint64_t *);
bool ff_vive_hthread_copy_dovi(uint64_t, uint64_t);
bool ff_vive_hthread_destroy_progress(uint64_t, uint64_t);
bool ff_vive_hthread_dimensions(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hthread_display_entry(uint64_t, uint64_t, uint64_t);
bool ff_vive_hthread_display_header(uint64_t, uint64_t);
bool ff_vive_hthread_displays(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hthread_drop_buffer(uint64_t);
bool ff_vive_hthread_drop_parameters(uint64_t, uint64_t);
bool ff_vive_hthread_drop_rpu(uint64_t);
bool ff_vive_hthread_drop_sps(uint64_t);
bool ff_vive_hthread_drop_views(uint64_t);
bool ff_vive_hthread_duplicate_views(uint64_t, uint64_t, uint64_t);
bool ff_vive_hthread_eos(uint64_t);
bool ff_vive_hthread_equal_views(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_flush_dovi(uint64_t);
bool ff_vive_hthread_flush_dpb(uint64_t);
bool ff_vive_hthread_flush_hardware(uint64_t);
bool ff_vive_hthread_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_frame_fields(uint64_t, uint64_t);
bool ff_vive_hthread_free_arrays(uint64_t);
bool ff_vive_hthread_free_displays(uint64_t);
bool ff_vive_hthread_free_fifo(uint64_t);
bool ff_vive_hthread_free_grain(uint64_t);
bool ff_vive_hthread_free_memory(uint64_t, uint64_t);
bool ff_vive_hthread_free_packet(uint64_t);
bool ff_vive_hthread_free_ps(uint64_t);
bool ff_vive_hthread_grain(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_hardware(uint64_t, uint64_t);
bool ff_vive_hthread_has_grain(uint64_t, uint64_t *);
bool ff_vive_hthread_init_bswap(uint64_t);
bool ff_vive_hthread_init_options(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hthread_init_stream(uint64_t);
bool ff_vive_hthread_initialize_local(uint64_t);
bool ff_vive_hthread_layer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_live(uint64_t, uint64_t *);
bool ff_vive_hthread_mark_grain(uint64_t);
bool ff_vive_hthread_no_memory(uint64_t *);
bool ff_vive_hthread_own_displays(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_payload(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_progress(uint64_t, uint64_t);
bool ff_vive_hthread_progress_count(uint64_t, uint64_t *);
bool ff_vive_hthread_ps_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_publish_displays(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hthread_read_extra(uint64_t, uint64_t *);
bool ff_vive_hthread_replace_dovi(uint64_t, uint64_t);
bool ff_vive_hthread_replace_ps(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hthread_replace_sei(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hthread_reset_sei(uint64_t);
bool ff_vive_hthread_retain(uint64_t, uint64_t, uint64_t);
bool ff_vive_hthread_sei_fields(uint64_t, uint64_t);
bool ff_vive_hthread_stream_fields(uint64_t, uint64_t);
bool ff_vive_hthread_unref_frame(uint64_t);
bool ff_vive_hthread_view_counts(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
