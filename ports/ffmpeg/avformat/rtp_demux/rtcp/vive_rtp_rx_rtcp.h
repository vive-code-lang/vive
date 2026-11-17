/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_RX_RTCP_H
#define VIVE_RTP_RX_RTCP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rtp_rx_rtcp_parse(const uint8_t *src, size_t size, uint64_t job, uint64_t *result);
bool vive_rtp_rx_rtcp_report(uint64_t job, uint64_t output, uint64_t dynamic, uint64_t count, uint64_t *result);
bool vive_rtp_rx_rtcp_feedback(uint64_t job, uint64_t output, uint64_t dynamic, uint64_t *result);
bool vive_rtp_rx_rtcp_punch(uint8_t *packet, size_t size, uint64_t job);

bool ff_vive_rxcp_now(uint64_t *time);
bool ff_vive_rxcp_short_sr(uint64_t job, uint64_t *error);
bool ff_vive_rxcp_sender(uint64_t job, uint64_t ssrc, uint64_t ntp, uint64_t rtp, uint64_t packets, uint64_t bytes, uint64_t reception);
bool ff_vive_rxcp_origin(uint64_t job, uint64_t *first, uint64_t *base);
bool ff_vive_rxcp_set_origin(uint64_t job, uint64_t ntp, uint64_t base, uint64_t offset);
bool ff_vive_rxcp_octets(uint64_t job, uint64_t *total, uint64_t *last);
bool ff_vive_rxcp_count(uint64_t job, uint64_t total);
bool ff_vive_rxcp_mark_report(uint64_t job, uint64_t total);
bool ff_vive_rxcp_stats(uint64_t job, uint64_t *cycles, uint64_t *maximum, uint64_t *base, uint64_t *received, uint64_t *prior, uint64_t *expected_prior, uint64_t *jitter);
bool ff_vive_rxcp_mark_stats(uint64_t job, uint64_t expected, uint64_t received);
bool ff_vive_rxcp_last_sender(uint64_t job, uint64_t *ntp, uint64_t *reception);
bool ff_vive_rxcp_ssrc(uint64_t job, uint64_t *id);
bool ff_vive_rxcp_cname_length(uint64_t job, uint64_t *size);
bool ff_vive_rxcp_cname(uint64_t job, uint64_t size);
bool ff_vive_rxcp_w8(uint64_t job, uint64_t value);
bool ff_vive_rxcp_w16(uint64_t job, uint64_t value);
bool ff_vive_rxcp_w32(uint64_t job, uint64_t value);
bool ff_vive_rxcp_open(uint64_t job, uint64_t *ok);
bool ff_vive_rxcp_flush(uint64_t job);
bool ff_vive_rxcp_close(uint64_t job, uint64_t *size, uint64_t *has_buffer);
bool ff_vive_rxcp_send(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_rxcp_free(uint64_t job);
bool ff_vive_rxcp_trace_size(uint64_t job, uint64_t size);
bool ff_vive_rxcp_trace_sent(uint64_t job, uint64_t sent);
bool ff_vive_rxcp_queue(uint64_t job, uint64_t *previous, uint64_t *head);
bool ff_vive_rxcp_queued(uint64_t node, uint64_t *seq, uint64_t *next);
bool ff_vive_rxcp_keyframe(uint64_t job, uint64_t *yes);
bool ff_vive_rxcp_feedback_time(uint64_t job, uint64_t *time);
bool ff_vive_rxcp_set_feedback_time(uint64_t job, uint64_t time);
bool ff_vive_rxcp_send_prefix(uint64_t job, uint64_t size);
#endif
