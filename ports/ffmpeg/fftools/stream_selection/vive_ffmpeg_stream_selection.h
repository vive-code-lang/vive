/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_STREAM_SELECTION_H
#define VIVE_FFMPEG_STREAM_SELECTION_H
#include <stdbool.h>
#include <stdint.h>

bool ffsel_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_append_group(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_append_label(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_append_unlabeled(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_attachments(uint64_t, uint64_t *);
bool ffsel_clear_pad(uint64_t, uint64_t);
bool ffsel_connect_heartbeat(uint64_t, uint64_t, uint64_t);
bool ffsel_copy_pad(uint64_t, uint64_t, uint64_t *);
bool ffsel_empty(uint64_t, uint64_t *);
bool ffsel_empty_allowed(uint64_t, uint64_t *);
bool ffsel_enabled(uint64_t, uint64_t, uint64_t *);
bool ffsel_error(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_graph_count(uint64_t *);
bool ffsel_groups(uint64_t, uint64_t *);
bool ffsel_guess(uint64_t, uint64_t, uint64_t *);
bool ffsel_heartbeat_source(uint64_t, uint64_t, uint64_t *);
bool ffsel_heartbeat_target(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_inputs(uint64_t *);
bool ffsel_label_matches(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_log_mapping(uint64_t, uint64_t);
bool ffsel_map(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_mapping_at(uint64_t, uint64_t, uint64_t *);
bool ffsel_mux_count(uint64_t, uint64_t *);
bool ffsel_output_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_outputs(uint64_t, uint64_t *);
bool ffsel_pad(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_pictures(uint64_t, uint64_t *);
bool ffsel_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_stream(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_streams(uint64_t, uint64_t *);
bool ffsel_sub_output(uint64_t, uint64_t *, uint64_t *);
bool ffsel_sub_props(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_tile(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffsel_tile_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffsel_unknown(uint64_t *, uint64_t *);
bool vive_ffmpeg_create_streams(uint64_t x0, uint64_t *result);
#endif
