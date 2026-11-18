/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LAVFI_H
#define VIVE_LAVFI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_lavfi_allocate(uint64_t, uint64_t *);
bool ff_vive_lavfi_allocate_frame(uint64_t, uint64_t *);
bool ff_vive_lavfi_attach_metadata(uint64_t, uint64_t *);
bool ff_vive_lavfi_audio_info(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_audio_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lavfi_audio_sink(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_caption(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_caption_map(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_caption_size(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lavfi_caption_stream(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_clock_key(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_close(uint64_t);
bool ff_vive_lavfi_close_links(uint64_t);
bool ff_vive_lavfi_configure(uint64_t, uint64_t *);
bool ff_vive_lavfi_connect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_copy_audio(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_dump(uint64_t, uint64_t *);
bool ff_vive_lavfi_finish(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_finished(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_has_metadata(uint64_t, uint64_t *);
bool ff_vive_lavfi_initialize_sink(uint64_t, uint64_t *);
bool ff_vive_lavfi_installed(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_kind(uint64_t, uint64_t *);
bool ff_vive_lavfi_load_file(uint64_t, uint64_t *);
bool ff_vive_lavfi_log_graph(uint64_t, uint64_t, uint64_t);
bool ff_vive_lavfi_map_label(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_maps(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_mark_eof(uint64_t, uint64_t);
bool ff_vive_lavfi_new_stream(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_next_link(uint64_t, uint64_t *);
bool ff_vive_lavfi_options(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lavfi_packed_samples(uint64_t, uint64_t *);
bool ff_vive_lavfi_parse(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lavfi_peek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_pending(uint64_t, uint64_t *);
bool ff_vive_lavfi_release_frame(uint64_t);
bool ff_vive_lavfi_save_caption(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_sink_array(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_sink_count(uint64_t, uint64_t *);
bool ff_vive_lavfi_stream_info(uint64_t, uint64_t, uint64_t *);
bool ff_vive_lavfi_take_frame(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lavfi_take_pending(uint64_t);
bool ff_vive_lavfi_unref_frame(uint64_t);
bool ff_vive_lavfi_url_text(uint64_t);
bool ff_vive_lavfi_video_info(uint64_t, uint64_t);
bool ff_vive_lavfi_video_sink(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lavfi_wrap_frame(uint64_t, uint64_t *);
bool vive_lavfi_close(uint64_t x0, uint64_t *result);
bool vive_lavfi_label(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_lavfi_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_lavfi_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
