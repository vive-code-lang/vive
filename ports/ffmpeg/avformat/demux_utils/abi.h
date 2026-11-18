/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_UTILS_ABI_H
#define VIVE_DEMUX_UTILS_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_du_parser_get(uint64_t, uint64_t *);
bool ff_vive_du_parser_set(uint64_t, uint64_t);
bool ff_vive_du_chapter_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_du_set_monotonic(uint64_t, uint64_t);
bool ff_vive_du_chapter_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_du_new_chapter(uint64_t *);
bool ff_vive_du_add_chapter(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_free_chapter(uint64_t);
bool ff_vive_du_chapter_title(uint64_t, uint64_t);
bool ff_vive_du_chapter_values(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_du_chapter_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_du_stream_count(uint64_t, uint64_t *);
bool ff_vive_du_stream_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_stream_id(uint64_t, uint64_t *);
bool ff_vive_du_picture_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_du_picture_warning(uint64_t, uint64_t);
bool ff_vive_du_enqueue(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_create_stream(uint64_t, uint64_t *);
bool ff_vive_du_remove_stream(uint64_t, uint64_t);
bool ff_vive_du_clear_picture(uint64_t, uint64_t);
bool ff_vive_du_buffer_size(uint64_t, uint64_t *);
bool ff_vive_du_take_buffer(uint64_t, uint64_t, uint64_t);
bool ff_vive_du_read_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_mark_picture(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_du_side_data(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_copy(uint64_t, const uint8_t *, size_t);
bool ff_vive_du_control_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_du_control_play(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_io_pause(uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_has_command(uint64_t, uint64_t *);
bool ff_vive_du_invoke_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_allocate_extra(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_du_io_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_du_clear_extra(uint64_t);
bool ff_vive_du_extra_warning(uint64_t, uint64_t);
bool vive_demux_utils_parser(uint64_t, uint64_t *);
bool vive_demux_utils_need_parsing(uint64_t, uint64_t);
bool vive_demux_utils_chapter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_find_stream(uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_queue_pictures(uint64_t, uint64_t *);
bool vive_demux_utils_add_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_encode_change(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_attach_change(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_playback(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_read_extra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_utils_avci(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
