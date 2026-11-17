/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CHANNEL_SPLIT_H
#define VIVE_FFMPEG_CHANNEL_SPLIT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_channelsplit_init(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_channelsplit_uninit(uint64_t);
bool vive_channelsplit_formats(uint64_t, uint64_t, uint64_t *);
bool vive_channelsplit_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vcs_copy_selection(uint64_t, uint64_t *, uint64_t *);
bool vcs_parse_selection(uint64_t, uint64_t *, uint64_t *);
bool vcs_allocate_map(uint64_t, uint64_t);
bool vcs_selected_channel(uint64_t, uint64_t, uint64_t *);
bool vcs_create_pad(uint64_t, uint64_t);
bool vcs_input_index(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vcs_missing_channel(uint64_t);
bool vcs_append_pad(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcs_clear_selection(uint64_t);
bool vcs_clear_input_layout(uint64_t);
bool vcs_clear_map(uint64_t);
bool vcs_planar_formats(uint64_t, uint64_t *);
bool vcs_publish_input(uint64_t, uint64_t *);
bool vcs_mapped_channel(uint64_t, uint64_t, uint64_t *);
bool vcs_custom_layout(uint64_t, uint64_t, uint64_t *);
bool vcs_set_channel(uint64_t, uint64_t, uint64_t);
bool vcs_canonical_layout(uint64_t, uint64_t *);
bool vcs_publish_output(uint64_t, uint64_t, uint64_t *);
bool vcs_get_output_status(uint64_t, uint64_t, uint64_t *);
bool vcs_stop_input(uint64_t, uint64_t);
bool vcs_consume(uint64_t, uint64_t *, uint64_t *);
bool vcs_clone(uint64_t, uint64_t *);
bool vcs_select_plane(uint64_t, uint64_t, uint64_t);
bool vcs_copy_output_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcs_free_frame(uint64_t);
bool vcs_send_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcs_input_status(uint64_t, uint64_t *, uint64_t *);
bool vcs_set_output_status(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcs_wanted(uint64_t, uint64_t);
bool vcs_request_input(uint64_t);

#endif
