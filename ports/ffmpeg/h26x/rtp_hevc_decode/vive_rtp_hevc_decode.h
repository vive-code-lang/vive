/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_HEVC_DECODE_H
#define VIVE_RTP_HEVC_DECODE_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool ff_vive_rhevc_short(uint64_t job, uint64_t *status);
bool ff_vive_rhevc_layer(uint64_t job, uint64_t *status);
bool ff_vive_rhevc_temporal(uint64_t job, uint64_t *status);
bool ff_vive_rhevc_type(uint64_t job, uint64_t kind, uint64_t *status);
bool ff_vive_rhevc_aggregate(uint64_t job, uint64_t pos, uint64_t skip, uint64_t *status);
bool ff_vive_rhevc_fragment(uint64_t job, uint64_t pos, uint64_t start, uint64_t header, uint64_t size, uint64_t *status);
bool ff_vive_rhevc_trace_fu(uint64_t job, uint64_t kind, uint64_t length);
bool ff_vive_rhevc_short_fu(uint64_t job, uint64_t length, uint64_t *status);
bool ff_vive_rhevc_empty_fu(uint64_t *status);
bool ff_vive_rhevc_flags(uint64_t job, uint64_t *status);
bool ff_vive_rhevc_paci(uint64_t job, uint64_t *status);
bool ff_vive_rhevc_stream(uint64_t job);
bool vive_rtp_hevc_header(uint64_t first, uint64_t second, uint64_t *kind, uint64_t *layer, uint64_t *temporal);
bool vive_rtp_hevc_receive(const uint8_t *src, size_t src_len, uint64_t job, uint64_t don, uint64_t *status);
bool ff_vive_rhevc_framesize(uint64_t job, uint64_t offset);
bool ff_vive_rhevc_fmtp(uint64_t job, uint64_t offset, uint64_t *status);
bool ff_vive_rhevc_size(uint64_t job, uint64_t group, uint64_t *size);
bool ff_vive_rhevc_allocate(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_rhevc_copy(uint64_t job, uint64_t group, uint64_t at, uint64_t size);
bool ff_vive_rhevc_release(uint64_t job, uint64_t group);
bool ff_vive_rhevc_set(uint64_t job, uint64_t group);
bool ff_vive_rhevc_profile(uint64_t job, uint64_t id);
bool ff_vive_rhevc_enable_don(uint64_t job);
bool ff_vive_rhevc_don(uint64_t job, uint64_t *value);
bool ff_vive_rhevc_trace_don(uint64_t job, uint64_t field, uint64_t value);
bool vive_rtp_hevc_attribute(const uint8_t *attr, size_t attr_len, const uint8_t *value, size_t value_len, uint64_t job);
bool vive_rtp_hevc_line(const uint8_t *line, size_t line_len, uint64_t job, uint64_t stream, uint64_t *status);
#endif
