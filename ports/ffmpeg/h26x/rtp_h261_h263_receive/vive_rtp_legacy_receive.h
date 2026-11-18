/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RTP_LEGACY_RECEIVE_H
#define VIVE_RTP_LEGACY_RECEIVE_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
bool vive_rtp_legacy_close(uint64_t owner);
bool ff_vive_lr_release(uint64_t owner);
bool vive_rtp_legacy_receive(const uint8_t *input, size_t padded, uint64_t job, uint64_t size,
                             uint64_t ts, uint64_t marker, uint64_t h263, uint64_t *ret);
bool vive_rtp_h263_modern_packet(const uint8_t *input, size_t size, uint64_t job, uint64_t *ret);
bool vive_rtp_h263_restore(const uint8_t *src, size_t length, uint8_t *out, size_t capacity,
                           uint64_t at, uint64_t n, uint64_t prefix);
bool vive_rtp_h263_modern_header(uint64_t value, uint64_t *prefix, uint64_t *skip);
bool ff_vive_lr_state(uint64_t job, uint64_t *open, uint64_t *clock, uint64_t *byte,
                      uint64_t *bits, uint64_t *modern);
bool ff_vive_lr_tail(uint64_t job, uint64_t byte, uint64_t bits);
bool ff_vive_lr_discard(uint64_t job);
bool ff_vive_lr_open(uint64_t job, uint64_t *ret);
bool ff_vive_lr_timestamp(uint64_t job, uint64_t clock);
bool ff_vive_lr_append(uint64_t job, uint64_t pos, uint64_t size);
bool ff_vive_lr_byte(uint64_t job, uint64_t octet);
bool ff_vive_lr_finalize(uint64_t job, uint64_t *ret);
bool ff_vive_lr_key(uint64_t job);
bool ff_vive_lr_detect(uint64_t job);
bool ff_vive_lr_plus(uint64_t job, uint64_t *ret);
bool ff_vive_lr_diagnostic(uint64_t job, uint64_t tag, uint64_t length, uint64_t header);
bool ff_vive_lr_error(uint64_t kind, uint64_t *ret);
bool ff_vive_lr_bits(uint64_t job, uint64_t at, uint64_t length, uint64_t ebit, uint64_t *ret);
bool ff_vive_lr_skip(uint64_t job, uint64_t width);
bool ff_vive_lr_get(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_lr_left(uint64_t job, uint64_t *remaining);
bool ff_vive_lr_packet(uint64_t job, uint64_t size, uint64_t *ret);
bool ff_vive_lr_fill(uint64_t job, uint64_t start, uint64_t length, uint64_t prefix);
#endif
