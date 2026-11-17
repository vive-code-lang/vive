/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_COMMAND_REPORT_H
#define VIVE_FFMPEG_COMMAND_REPORT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffmpeg_progress_report(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_ffmpeg_report_maps(void);

bool ffmap_attachment(uint64_t, uint64_t);
bool ffmap_codec_name(uint64_t, uint64_t *);
bool ffmap_codecs(uint64_t, uint64_t *, uint64_t *);
bool ffmap_copy(void);
bool ffmap_descriptor(uint64_t, uint64_t *);
bool ffmap_encoder(uint64_t);
bool ffmap_end_line(void);
bool ffmap_filter(uint64_t);
bool ffmap_graph(uint64_t);
bool ffmap_has_encoder(uint64_t, uint64_t *);
bool ffmap_header(uint64_t *, uint64_t *, uint64_t *);
bool ffmap_input(uint64_t, uint64_t, uint64_t);
bool ffmap_input_fields(uint64_t, uint64_t *, uint64_t *);
bool ffmap_input_filter(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ffmap_names(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffmap_next_input(uint64_t, uint64_t *);
bool ffmap_next_output(uint64_t, uint64_t *);
bool ffmap_output_fields(uint64_t, uint64_t *, uint64_t *);
bool ffmap_output_graph(uint64_t, uint64_t *);
bool ffmap_same(uint64_t, uint64_t, uint64_t *);
bool ffmap_simple(uint64_t, uint64_t *);
bool ffmap_stream(uint64_t);
bool ffpr_begin(uint64_t);
bool ffpr_bitrate(uint64_t, uint64_t, uint64_t);
bool ffpr_close_error(uint64_t);
bool ffpr_close_progress(uint64_t *);
bool ffpr_copy_mode(uint64_t *, uint64_t *);
bool ffpr_counts(uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpr_elapsed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpr_file_size(uint64_t *);
bool ffpr_finish(uint64_t);
bool ffpr_free_human(uint64_t);
bool ffpr_kind(uint64_t, uint64_t *, uint64_t *);
bool ffpr_last_video(uint64_t);
bool ffpr_next(uint64_t, uint64_t *);
bool ffpr_other_video(uint64_t, uint64_t, uint64_t);
bool ffpr_output_ready(uint64_t *, uint64_t *);
bool ffpr_publish(uint64_t, uint64_t, uint64_t);
bool ffpr_put_size(uint64_t, uint64_t, uint64_t);
bool ffpr_put_time(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpr_quality(uint64_t, uint64_t *, uint64_t *);
bool ffpr_quiet_info(uint64_t *);
bool ffpr_save_copy_start(uint64_t);
bool ffpr_save_time(uint64_t, uint64_t);
bool ffpr_script_size(uint64_t, uint64_t, uint64_t);
bool ffpr_script_time(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpr_send_progress(uint64_t, uint64_t);
bool ffpr_settings(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffpr_speed(uint64_t, uint64_t, uint64_t);
bool ffpr_sync_counts(uint64_t, uint64_t *, uint64_t *);
bool ffpr_video(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffpr_video_counts(uint64_t, uint64_t *, uint64_t *);

#endif
