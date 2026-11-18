/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AMIX_H
#define VIVE_FFMPEG_AMIX_H
#include "amix_samples.h"

bool vam_downstream(uint64_t h, uint64_t *code);
bool vam_stop_input(uint64_t h, uint64_t index, uint64_t code);
bool vam_consume(uint64_t h, uint64_t index, uint64_t *raw);
bool vam_queue_time(uint64_t h, uint64_t frame, uint64_t *code);
bool vam_queue_audio(uint64_t h, uint64_t index, uint64_t frame, uint64_t *code);
bool vam_free(uint64_t raw);
bool vam_state(uint64_t h, uint64_t index, uint64_t *flags);
bool vam_set_state(uint64_t h, uint64_t index, uint64_t flags);
bool vam_available(uint64_t h, uint64_t index, uint64_t *count);
bool vam_timeline_size(uint64_t h, uint64_t *count);
bool vam_first_time(uint64_t h, uint64_t *present, uint64_t *count, uint64_t *pts);
bool vam_pop_time(uint64_t h);
bool vam_trim_time(uint64_t h, uint64_t count);
bool vam_next_time(uint64_t h, uint64_t *pts);
bool vam_set_time(uint64_t h, uint64_t pts);
bool vam_publish(uint64_t h, uint64_t code, uint64_t pts);
bool vam_scale_inputs(uint64_t h, uint64_t count);
bool vam_allocate(uint64_t h, uint64_t count, uint64_t *raw);
bool vam_read_audio(uint64_t h, uint64_t index, uint64_t frame, uint64_t count);
bool vam_planes(uint64_t h, uint64_t *count);
bool vam_sum_plane(uint64_t h, uint64_t index, uint64_t dest, uint64_t source, uint64_t plane);
bool vam_send(uint64_t h, uint64_t raw, uint64_t pts, uint64_t *code);
bool vam_ack(uint64_t h, uint64_t index, uint64_t *code, uint64_t *stamp);
bool vam_wanted(uint64_t h, uint64_t *yes);
bool vam_request(uint64_t h, uint64_t index);
bool vam_parse_one(uint64_t h, uint64_t offset, uint64_t *bits, uint64_t *tail, uint64_t *separator);
bool vam_write_weight(uint64_t h, uint64_t index, uint64_t bits);
bool vam_append_pad(uint64_t h, uint64_t index, uint64_t *code);
bool vam_prepare_dsp_weights(uint64_t h);
bool vam_prepare_storage(uint64_t h);
bool vam_allocate_fifo(uint64_t h, uint64_t index);
bool vam_prepare_levels(uint64_t h);
bool vam_reset_scales(uint64_t h);
bool vam_report_format(uint64_t h);
bool vam_has_fifos(uint64_t h, uint64_t *yes);
bool vam_free_fifo(uint64_t h, uint64_t i);

bool vive_amix_activate(uint64_t ctx, uint64_t inputs, uint64_t mode, uint64_t eof, uint64_t oom, uint64_t *code);
bool vive_amix_clear_time(uint64_t ctx);
bool vive_amix_init(uint64_t ctx, uint64_t inputs, uint64_t oom, uint8_t *total, size_t bytes, uint64_t big, uint64_t *code);
bool vive_amix_config(uint64_t ctx, uint64_t inputs, uint64_t oom, uint64_t *code);
bool vive_amix_command(uint64_t ctx, uint64_t inputs, uint8_t *total, size_t bytes, uint64_t big);
bool vive_amix_release_fifos(uint64_t ctx, uint64_t inputs);
#endif
