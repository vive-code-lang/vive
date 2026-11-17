/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_MUX_H
#define VIVE_RTP_MUX_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_rtp_mux_supported(uint64_t codec, uint64_t *yes);
bool ff_vive_tx_state(uint64_t job, uint64_t *first, uint64_t *octets, uint64_t *last_octets, uint64_t *last_time, uint64_t *flags, uint64_t *base, uint64_t *pts, uint64_t *codec, uint64_t *capacity, uint64_t *channels, uint64_t *bits, uint64_t *interlaced, uint64_t *key);
bool ff_vive_tx_now(uint64_t *now);
bool ff_vive_tx_report(uint64_t job, uint64_t time);
bool ff_vive_tx_reported(uint64_t job);
bool ff_vive_tx_current(uint64_t job, uint64_t stamp);
bool ff_vive_tx_stamp(uint64_t job, uint64_t stamp);
bool ff_vive_tx_staged(uint64_t job, uint64_t *offset, uint64_t *frames, uint64_t *maximum, uint64_t *frame_size);
bool ff_vive_tx_cursor(uint64_t job, uint64_t offset);
bool ff_vive_tx_frames(uint64_t job, uint64_t count);
bool ff_vive_tx_buffered(uint64_t job, uint64_t bytes, uint64_t marker);
bool ff_vive_tx_original(uint64_t job, uint64_t offset, uint64_t bytes, uint64_t marker);
bool ff_vive_tx_duration(uint64_t job, uint64_t *ticks);
bool ff_vive_tx_expired(uint64_t job, uint64_t *yes);
bool ff_vive_tx_size_log(uint64_t job, uint64_t size);
bool ff_vive_tx_invalid(uint64_t *status);
bool ff_vive_tx_codec(uint64_t job, uint64_t codec, uint64_t option);
bool vive_rtp_mux_write(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint64_t job, uint64_t *status);
bool ff_vive_th_streams(uint64_t job, uint64_t *count);
bool ff_vive_th_stream(uint64_t job, uint64_t *codec, uint64_t *audio, uint64_t *channels, uint64_t *rate, uint64_t *align, uint64_t *width, uint64_t *height, uint64_t *strict, uint64_t *id);
bool ff_vive_th_settings(uint64_t job, uint64_t *payload, uint64_t *ssrc, uint64_t *seq, uint64_t *exact, uint64_t *realtime, uint64_t *maximum, uint64_t *io);
bool ff_vive_th_payload_for(uint64_t job, uint64_t *type);
bool ff_vive_th_choose(uint64_t job, uint64_t type);
bool ff_vive_th_random(uint64_t *value);
bool ff_vive_th_seed(uint64_t job, uint64_t base, uint64_t ssrc, uint64_t first, uint64_t seq);
bool ff_vive_th_size(uint64_t job, uint64_t size);
bool ff_vive_th_alloc(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_th_free(uint64_t job);
bool ff_vive_th_payload_size(uint64_t job, uint64_t size);
bool ff_vive_th_cursor(uint64_t job, uint64_t size);
bool ff_vive_th_timebase(uint64_t job, uint64_t rate);
bool ff_vive_th_frames(uint64_t job, uint64_t frames);
bool ff_vive_th_extra_size(uint64_t job, uint64_t *size);
bool ff_vive_th_extra(uint64_t job, uint64_t at, uint64_t *byte);
bool ff_vive_th_length(uint64_t job, uint64_t size);
bool ff_vive_th_error(uint64_t job, uint64_t event, uint64_t *status);
bool vive_rtp_mux_header(uint64_t job, uint64_t *status);
bool ff_vive_tw_fields(uint64_t job, uint64_t *payload, uint64_t *seq, uint64_t *stamp, uint64_t *ssrc, uint64_t *packets, uint64_t *octets);
bool ff_vive_tw_clock(uint64_t job, uint64_t *first, uint64_t *base, uint64_t *num, uint64_t *den);
bool ff_vive_tw_report_at(uint64_t job, uint64_t time);
bool ff_vive_tw_sent(uint64_t job, uint64_t seq, uint64_t packets, uint64_t octets);
bool ff_vive_tw_name(uint64_t job, uint64_t *present, uint64_t *size);
bool ff_vive_tw_name_bytes(uint64_t job, uint64_t size);
bool ff_vive_tw_data(uint64_t job, uint64_t size);
bool ff_vive_tw_w8(uint64_t job, uint64_t value);
bool ff_vive_tw_w16(uint64_t job, uint64_t value);
bool ff_vive_tw_w32(uint64_t job, uint64_t value);
bool ff_vive_tw_flush(uint64_t job);
bool ff_vive_tw_trace_data(uint64_t job, uint64_t size);
bool ff_vive_tw_trailer(uint64_t job, uint64_t *output, uint64_t *flags);
bool ff_vive_tw_bye(uint64_t job, uint64_t tim);
bool vive_rtp_mux_datagram(uint64_t job, uint64_t size, uint64_t marker);
bool vive_rtp_mux_sender_report(uint64_t job, uint64_t time, uint64_t bye);
bool vive_rtp_mux_trailer(uint64_t job);
#endif
