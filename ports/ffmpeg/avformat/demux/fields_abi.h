/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_FIELDS_ABI_H
#define VIVE_DEMUX_FIELDS_ABI_H
#include <stdint.h>
#include <stdbool.h>

bool ff_vive_df_context(uint64_t ctx, uint64_t *no_fill, uint64_t *ignore_dts, uint64_t *debug_ts);
bool ff_vive_df_no_timestamps(uint64_t ctx, uint64_t *yes);
bool ff_vive_df_media(uint64_t stream, uint64_t *media, uint64_t *h264, uint64_t *hevc, uint64_t *vvc);
bool ff_vive_df_rates(uint64_t stream, uint64_t *rn, uint64_t *rd, uint64_t *an, uint64_t *ad, uint64_t *cn, uint64_t *cd, uint64_t *fields);
bool ff_vive_df_timebase(uint64_t stream, uint64_t *n, uint64_t *d);
bool ff_vive_df_audio_state(uint64_t stream, uint64_t *inited, uint64_t *rate);
bool ff_vive_df_audio_decoder(uint64_t stream, uint64_t size, uint64_t *samples, uint64_t *rate);
bool ff_vive_df_audio_parameters(uint64_t stream, uint64_t size, uint64_t *samples);
bool ff_vive_df_parser(uint64_t parser, uint64_t *b_picture, uint64_t *repetitions, uint64_t *offset);
bool ff_vive_df_delay_state(uint64_t stream, uint64_t *info, uint64_t *delay, uint64_t *decoded);
bool ff_vive_df_decoder_state(uint64_t stream, uint64_t *opened);
bool ff_vive_df_decoder_reorder(uint64_t stream, uint64_t *count);
bool ff_vive_df_packet(uint64_t data, uint64_t *pts, uint64_t *dts, uint64_t *duration, uint64_t *size, uint64_t *index);
bool ff_vive_df_write(uint64_t data, uint64_t pts, uint64_t dts, uint64_t duration);
bool ff_vive_df_order(uint64_t stream, uint64_t *previous, uint64_t *ordered, uint64_t *misordered);
bool ff_vive_df_set_order(uint64_t stream, uint64_t previous, uint64_t ordered, uint64_t misordered);
bool ff_vive_df_warn_order(uint64_t ctx, uint64_t dts, uint64_t previous, uint64_t misordered);
bool ff_vive_df_set_delay(uint64_t stream, uint64_t delay);
bool ff_vive_df_timestamp_info(uint64_t stream, uint64_t *current, uint64_t *bits, uint64_t *parse_offsets);
bool ff_vive_df_format_names(uint64_t ctx, uint64_t *mov, uint64_t *flv);
bool ff_vive_df_invalid(uint64_t ctx, uint64_t dts);
bool ff_vive_df_queues(uint64_t ctx, uint64_t *packet_head, uint64_t *parse_head);
bool ff_vive_df_initial_durations(uint64_t ctx, uint64_t stream, uint64_t index, uint64_t duration);
bool ff_vive_df_initial_times(uint64_t ctx, uint64_t index, uint64_t dts, uint64_t pts, uint64_t data);
bool ff_vive_df_ip(uint64_t stream, uint64_t *current, uint64_t *pts, uint64_t *duration);
bool ff_vive_df_set_ip(uint64_t stream, uint64_t pts, uint64_t duration);
bool ff_vive_df_set_current(uint64_t stream, uint64_t current);
bool ff_vive_df_intra(uint64_t stream, uint64_t *yes);
bool ff_vive_df_key(uint64_t data);
bool ff_vive_df_trace_input(uint64_t ctx, uint64_t stream, uint64_t parser, uint64_t data, uint64_t delayed, uint64_t delay, uint64_t single);
bool ff_vive_df_trace_output(uint64_t ctx, uint64_t stream, uint64_t data, uint64_t delayed, uint64_t delay);
bool ff_vive_df_insert(uint64_t stream, uint64_t delay, uint64_t pts);
bool ff_vive_df_select(uint64_t stream, uint64_t dts, uint64_t *result);
bool vive_demux_fields_frame_duration(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_demux_fields_delay_guessed(uint64_t, uint64_t *);
bool vive_demux_fields_compute(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_demux_fields_ts_samples(uint64_t, uint64_t, uint64_t *);
#endif
