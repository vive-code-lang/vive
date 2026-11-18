/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_AVC_DECODE_H
#define VIVE_RTP_AVC_DECODE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "vive_rtp_avc_sdp.h"

bool ff_vive_ravc_alloc(uint64_t job, uint64_t n, uint64_t *status);
bool ff_vive_ravc_fill_aggregate(uint64_t job, uint64_t skip, uint64_t mask, uint64_t *status);
bool ff_vive_ravc_fill_fragment(uint64_t job, uint64_t start, uint64_t *status);
bool ff_vive_ravc_count(uint64_t job, uint64_t type);
bool ff_vive_ravc_oversize(uint64_t job, uint64_t declared, uint64_t left, uint64_t *status);
bool vive_rtp_avc_aggregate(const uint8_t *src, size_t src_size, uint64_t job, uint64_t skip, uint64_t mask, uint64_t *status);
bool vive_rtp_avc_copy_aggregate(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t job, uint64_t skip, uint64_t mask);
bool vive_rtp_avc_fragment(uint64_t job, uint64_t length, uint64_t start, uint64_t header, uint64_t *status);
bool vive_rtp_avc_copy_fragment(const uint8_t *src, size_t src_size, const uint8_t *header, size_t header_size, uint8_t *dst, size_t dst_size, uint64_t start);
bool ff_vive_ravc_single(uint64_t job, uint64_t *status);
bool ff_vive_ravc_stap(uint64_t job, uint64_t *status);
bool ff_vive_ravc_fu(uint64_t job, uint64_t start, uint64_t header, uint64_t *status);
bool ff_vive_ravc_stream(uint64_t job);
bool ff_vive_ravc_empty(uint64_t job, uint64_t *status);
bool ff_vive_ravc_short(uint64_t job, uint64_t *status);
bool ff_vive_ravc_missing(uint64_t job, uint64_t type, uint64_t *status);
bool ff_vive_ravc_undefined(uint64_t job, uint64_t type, uint64_t *status);
bool vive_rtp_avc_type(uint64_t byte, uint64_t *kind);
bool vive_rtp_avc_receive(const uint8_t *src, size_t src_size, uint64_t job, uint64_t *status);
#endif
