/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_RX_PAYLOAD_H
#define VIVE_RTP_RX_PAYLOAD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rtp_rx_init_statistics(uint64_t stats, uint64_t seq);
bool vive_rtp_rx_jitter(uint64_t stats, uint64_t sent, uint64_t arrival);
bool vive_rtp_rx_finalize(uint64_t job, uint64_t stamp);
bool vive_rtp_rx_raw(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len);
bool vive_rtp_rx_parse_internal(const uint8_t *src, size_t len, uint64_t job, uint64_t *result);

bool ff_vive_rxpl_zero_stats(uint64_t stats);
bool ff_vive_rxpl_sequence(uint64_t stats, uint64_t *highest, uint64_t *cycles, uint64_t *bad, uint64_t *probation, uint64_t *received);
bool ff_vive_rxpl_set_sequence(uint64_t stats, uint64_t highest, uint64_t cycles, uint64_t bad, uint64_t probation, uint64_t received);
bool ff_vive_rxpl_window(uint64_t stats, uint64_t base, uint64_t expected_prior, uint64_t received_prior, uint64_t jitter, uint64_t transit);
bool ff_vive_rxpl_history(uint64_t stats, uint64_t *transit, uint64_t *jitter);
bool ff_vive_rxpl_set_jitter(uint64_t stats, uint64_t transit, uint64_t jitter);
bool ff_vive_rxpl_source(uint64_t job, uint64_t ssrc, uint64_t *type, uint64_t *previous, uint64_t *stats);
bool ff_vive_rxpl_bad_seq(uint64_t job, uint64_t kind, uint64_t seq, uint64_t expected);
bool ff_vive_rxpl_record_seq(uint64_t job, uint64_t seq);
bool ff_vive_rxpl_consumer(uint64_t job, uint64_t *callback, uint64_t *stream);
bool ff_vive_rxpl_dispatch(uint64_t job, uint64_t at, uint64_t size, uint64_t stamp, uint64_t seq, uint64_t flags, uint64_t *status, uint64_t *clock);
bool ff_vive_rxpl_alloc(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_rxpl_fill(uint64_t job, uint64_t at, uint64_t size);
bool ff_vive_rxpl_invalid_address(uint64_t *status);
bool ff_vive_rxpl_invalid_payload(uint64_t *status);
bool ff_vive_rxpl_packet_times(uint64_t job, uint64_t *pending, uint64_t *pts, uint64_t *dts);
bool ff_vive_rxpl_alloc_report(uint64_t job, uint64_t *ok);
bool ff_vive_rxpl_copy_report(uint64_t job);
bool ff_vive_rxpl_clear_pending(uint64_t job);
bool ff_vive_rxpl_missing_report(uint64_t job);
bool ff_vive_rxpl_last_report(uint64_t job, uint64_t *ntp, uint64_t *rtp);
bool ff_vive_rxpl_timebase(uint64_t job, uint64_t *num, uint64_t *den);
bool ff_vive_rxpl_alloc_reference(uint64_t job, uint64_t *ok);
bool ff_vive_rxpl_put_reference(uint64_t job, uint64_t wallclock, uint64_t flags);
bool ff_vive_rxpl_missing_reference(uint64_t job);
bool ff_vive_rxpl_streams(uint64_t job, uint64_t *count);
bool ff_vive_rxpl_timing(uint64_t job, uint64_t *range, uint64_t *offset, uint64_t *first, uint64_t *base, uint64_t *stamp, uint64_t *unwrapped);
bool ff_vive_rxpl_put_timing(uint64_t job, uint64_t base, uint64_t stamp, uint64_t unwrapped);
bool ff_vive_rxpl_put_pts(uint64_t job, uint64_t pts);
#endif
