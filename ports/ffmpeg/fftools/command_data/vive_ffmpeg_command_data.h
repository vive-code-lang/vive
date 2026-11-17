/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_COMMAND_DATA_H
#define VIVE_FFMPEG_COMMAND_DATA_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffmpeg_next_stream(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ffmpeg_frame_data(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ffmpeg_options_used(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_ffmpeg_command_close(uint64_t x0);

bool ffcd_clock(uint64_t, uint64_t);
bool ffcd_clone_encoder(uint64_t, uint64_t *);
bool ffcd_clone_side(uint64_t, uint64_t *);
bool ffcd_copy(uint64_t, uint64_t *, uint64_t *);
bool ffcd_data(uint64_t, uint64_t *);
bool ffcd_defaults(uint64_t, uint64_t *);
bool ffcd_existing(uint64_t, uint64_t *, uint64_t *);
bool ffcd_exit_message(uint64_t);
bool ffcd_files(uint64_t, uint64_t *);
bool ffcd_free_array(uint64_t);
bool ffcd_free_data(uint64_t);
bool ffcd_free_element(uint64_t, uint64_t);
bool ffcd_next_option(uint64_t, uint64_t *, uint64_t *);
bool ffcd_option_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffcd_option_message(uint64_t, uint64_t);
bool ffcd_peak(void);
bool ffcd_process_close(void);
bool ffcd_ref(uint64_t, uint64_t *);
bool ffcd_report_flags(uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffcd_resource_count(uint64_t, uint64_t *);
bool ffcd_show_graph(void);
bool ffcd_stream(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffcd_streams(uint64_t, uint64_t, uint64_t *);
bool ffcd_terminal(void);
bool ffcd_unref_dest(uint64_t);
bool ffcd_unref_source(uint64_t);

#endif
