/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_DURATION_ABI_H
#define VIVE_DEMUX_DURATION_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_demux_duration_estimate(uint64_t ctx, uint64_t old_offset);

bool ff_vive_du_format(uint64_t ctx, uint64_t *fmt, uint64_t *io, uint64_t *flags);
bool ff_vive_du_seekable(uint64_t io, uint64_t *flags);
bool ff_vive_du_size(uint64_t io, uint64_t *size);
bool ff_vive_du_global_times(uint64_t ctx, uint64_t *start, uint64_t *duration, uint64_t *rate);
bool ff_vive_du_global_start(uint64_t ctx, uint64_t start);
bool ff_vive_du_global_duration(uint64_t ctx, uint64_t duration);
bool ff_vive_du_global_rate(uint64_t ctx, uint64_t rate);
bool ff_vive_du_stream_times(uint64_t stream, uint64_t *start, uint64_t *duration, uint64_t *num, uint64_t *den, uint64_t *kind);
bool ff_vive_du_stream_start(uint64_t stream, uint64_t start);
bool ff_vive_du_stream_duration(uint64_t stream, uint64_t duration);
bool ff_vive_du_next_program(uint64_t ctx, uint64_t prev, uint64_t index, uint64_t *program);
bool ff_vive_du_program_count(uint64_t ctx, uint64_t *count);
bool ff_vive_du_program_at(uint64_t ctx, uint64_t index, uint64_t *program);
bool ff_vive_du_program_times(uint64_t program, uint64_t *start, uint64_t *end);
bool ff_vive_du_program_start(uint64_t program, uint64_t start);
bool ff_vive_du_program_end(uint64_t program, uint64_t end);
bool ff_vive_du_rates(uint64_t stream, uint64_t *rate, uint64_t *decoder, uint64_t *frames);
bool ff_vive_du_stream_rate(uint64_t stream, uint64_t rate);
bool ff_vive_du_data_offset(uint64_t ctx, uint64_t *offset);
bool ff_vive_du_pts_options(uint64_t ctx, uint64_t *size, uint64_t *skip, uint64_t *again, uint64_t *packet);
bool ff_vive_du_flush(uint64_t ctx);
bool ff_vive_du_parse_state(uint64_t stream, uint64_t *first, uint64_t *parser);
bool ff_vive_du_close_parser(uint64_t stream, uint64_t parser);
bool ff_vive_du_skip_changes(uint64_t ctx, uint64_t skip);
bool ff_vive_du_seek(uint64_t ctx, uint64_t pos);
bool ff_vive_du_read(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_du_packet_times(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *duration, uint64_t *size);
bool ff_vive_du_frame_time(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t *num, uint64_t *den);
bool ff_vive_du_packet_duration(uint64_t packet, uint64_t duration);
bool ff_vive_du_unref(uint64_t packet);
bool ff_vive_du_last_duration(uint64_t stream, uint64_t *duration);
bool ff_vive_du_set_last(uint64_t stream, uint64_t duration);
bool ff_vive_du_reset_timestamps(uint64_t stream, uint64_t missing, uint64_t *count);
bool ff_vive_du_reorder_time(uint64_t stream, uint64_t index, uint64_t stamp);
bool ff_vive_du_set_method(uint64_t ctx, uint64_t method);
bool ff_vive_du_method(uint64_t ctx, uint64_t *method);
bool ff_vive_du_outlier(uint64_t ctx, uint64_t field, uint64_t stamp);
bool ff_vive_du_no_start(uint64_t ctx, uint64_t index);
bool ff_vive_du_skipped(uint64_t ctx);
bool ff_vive_du_no_pts(uint64_t ctx, uint64_t index);
bool ff_vive_du_no_ts(uint64_t ctx, uint64_t index);
bool ff_vive_du_rate_warning(uint64_t ctx);
bool ff_vive_du_log_stream(uint64_t ctx, uint64_t stream, uint64_t index);
bool ff_vive_du_log_format(uint64_t ctx, const uint8_t *label, size_t length);
#endif
