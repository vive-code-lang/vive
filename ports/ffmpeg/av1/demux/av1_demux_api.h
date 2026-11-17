/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_DEMUX_API_H
#define VIVE_AV1_DEMUX_API_H
#include <stdbool.h>
#include <stdint.h>
bool vive_av1_demux_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_demux_close(uint64_t);
bool vive_av1_annex_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_av1_low_overhead_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_a1d_filter(uint64_t job, uint64_t *found);
bool ff_vive_a1d_stream(uint64_t job, uint64_t *made);
bool ff_vive_a1d_describe(uint64_t job, uint64_t pts_bits, uint64_t time_num, uint64_t time_den);
bool ff_vive_a1d_alloc(uint64_t job, uint64_t *status);
bool ff_vive_a1d_copy(uint64_t job, uint64_t *status);
bool ff_vive_a1d_start(uint64_t job, uint64_t *status);
bool ff_vive_a1d_close(uint64_t job);
bool ff_vive_a1d_log(uint64_t job, uint64_t reason);
bool ff_vive_a1d_send(uint64_t job, uint64_t *status);
bool ff_vive_a1d_receive(uint64_t job, uint64_t *status);
bool ff_vive_a1d_packet_read(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_a1d_eof(uint64_t job, uint64_t *ended);
bool ff_vive_a1d_at_temporal(uint64_t job);
bool ff_vive_a1d_pending(uint64_t job, uint64_t *temporal, uint64_t *frame);
bool ff_vive_a1d_temporal(uint64_t job, uint64_t value);
bool ff_vive_a1d_frame(uint64_t job, uint64_t value);
bool ff_vive_a1d_byte(uint64_t job, uint64_t *byte, uint64_t *error, uint64_t *ended);
bool ff_vive_a1d_position(uint64_t job, uint64_t pos);
bool ff_vive_a1d_flush(uint64_t job);
bool ff_vive_a1d_seekback(uint64_t job, uint64_t *status);
bool ff_vive_a1d_prefix(uint64_t job, uint64_t *status);
bool ff_vive_a1d_span(uint64_t job, uint64_t length, uint64_t *status);
bool ff_vive_a1d_rewind(uint64_t job, uint64_t length);
#endif
