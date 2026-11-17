/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_DEMUX_H
#define VIVE_RTP_DEMUX_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include "vive_rtp_rx_rtcp.h"
#include "vive_rtp_rx_payload.h"

bool ff_vive_rq_snapshot(uint64_t ctx, uint64_t *seq, uint64_t *head, uint64_t *length, uint64_t *capacity);
bool ff_vive_rq_node(uint64_t node, uint64_t *seq, uint64_t *next, uint64_t *received);
bool ff_vive_rq_retire(uint64_t ctx);
bool ff_vive_rq_reset_state(uint64_t ctx);
bool ff_vive_rq_process(uint64_t job, uint64_t node, uint64_t *status);
bool ff_vive_rq_insert(uint64_t job, uint64_t previous, uint64_t seq, uint64_t *status);
bool ff_vive_rq_commit(uint64_t job);
bool ff_vive_rq_previous(uint64_t ctx, uint64_t *status);
bool ff_vive_rq_set_previous(uint64_t ctx, uint64_t result);
bool ff_vive_rq_drain(uint64_t job, uint64_t *available, uint64_t *status);
bool ff_vive_rq_mode(uint64_t ctx, uint64_t *stream, uint64_t *protected);
bool ff_vive_rq_decrypt(uint64_t job, uint64_t *status);
bool ff_vive_rq_input(uint64_t job, uint64_t ctx, uint64_t *status);
bool ff_vive_rq_control(uint64_t job, uint64_t *status);
bool ff_vive_rq_jitter(uint64_t job, uint64_t timestamp);
bool ff_vive_rq_old(uint64_t ctx);
bool ff_vive_rq_full(uint64_t ctx);
bool ff_vive_rq_missing(uint64_t ctx, uint64_t count);
bool vive_rtp_demux_distance(uint64_t seq, uint64_t previous, uint64_t *delta);
bool vive_rtp_demux_queue_time(uint64_t ctx, uint64_t *timestamp);
bool vive_rtp_demux_reset(uint64_t ctx);
bool vive_rtp_demux_take(const uint8_t *src, size_t src_len, uint64_t job, uint64_t ctx, uint64_t has_input, uint64_t *status);
bool vive_rtp_demux_receive(uint64_t job, uint64_t ctx, uint64_t has_owner, uint64_t *status);
bool ff_vive_rs_entry(uint64_t job, uint64_t index, uint64_t *handler, uint64_t *media, uint64_t *id, uint64_t *equal);
bool ff_vive_rs_alloc(uint64_t job, uint64_t *ctx);
bool ff_vive_rs_init(uint64_t job, uint64_t ctx, uint64_t payload, uint64_t capacity, uint64_t ntp);
bool ff_vive_rs_stats(uint64_t ctx, uint64_t base);
bool ff_vive_rs_params(uint64_t ctx, uint64_t *present, uint64_t *codec, uint64_t *g722, uint64_t *mulaw, uint64_t *channels, uint64_t *rate);
bool ff_vive_rs_rate(uint64_t ctx, uint64_t rate);
bool ff_vive_rs_bits(uint64_t codec, uint64_t *bits);
bool ff_vive_rs_pcm(uint64_t ctx, uint64_t bits, uint64_t align, uint64_t bitrate);
bool ff_vive_rs_hostname(uint64_t ctx);
bool ff_vive_rs_crypto(uint64_t job, uint64_t *status);
bool ff_vive_rs_enable_crypto(uint64_t job);
bool ff_vive_rs_reset(uint64_t ctx);
bool ff_vive_rs_free_crypto(uint64_t ctx);
bool ff_vive_rs_free(uint64_t ctx);
bool ff_vive_rs_alloc_fmtp(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_rs_text(uint64_t job, uint64_t at);
bool ff_vive_rs_next(uint64_t job, uint64_t *available);
bool ff_vive_rs_apply(uint64_t job, uint64_t *status, uint64_t *unsupported);
bool ff_vive_rs_free_fmtp(uint64_t job);
bool ff_vive_rs_unref(uint64_t job);
bool ff_vive_rs_close_bytes(uint64_t job, uint64_t stream);
bool ff_vive_rs_wrap(uint64_t job, uint64_t *status, uint64_t *size);
bool ff_vive_rs_free_bytes(uint64_t job);
bool vive_rtp_demux_find(uint64_t job, uint64_t media, uint64_t query, uint64_t by_name, uint64_t *found);
bool vive_rtp_demux_open(uint64_t job, uint64_t payload, uint64_t capacity, uint64_t *result);
bool vive_rtp_demux_crypto(uint64_t job);
bool vive_rtp_demux_close(uint64_t ctx);
bool vive_rtp_demux_fmtp(const uint8_t *src, size_t src_len, uint64_t job, uint64_t *status);
bool vive_rtp_demux_finalize_buffer(uint64_t job, uint64_t stream, uint64_t *result);
#endif
