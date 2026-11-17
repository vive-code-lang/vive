/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_AVC_SDP_H
#define VIVE_RTP_AVC_SDP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rtp_avc_sdp_line(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtp_avc_fmtp(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rtp_avc_sprop(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtp_avc_append_set(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_rtp_avc_framesize(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_rtp_avc_sdp_close(uint64_t, uint64_t);

bool ff_vive_ravcs_decode(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ravcs_grow(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ravcs_store(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ravcs_size(uint64_t, uint64_t);
bool ff_vive_ravcs_mode(uint64_t, uint64_t);
bool ff_vive_ravcs_unsupported(uint64_t);
bool ff_vive_ravcs_profile(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ravcs_missing(uint64_t);
bool ff_vive_ravcs_reset(uint64_t);
bool ff_vive_ravcs_sets(uint64_t, uint64_t *);
bool ff_vive_ravcs_describe_sets(uint64_t);
bool ff_vive_ravcs_line_size(uint64_t, uint64_t);
bool ff_vive_ravcs_line_fields(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ravcs_trailing_height(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ravcs_counter(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ravcs_describe_count(uint64_t, uint64_t);
#endif
