/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_W64_MUX_H
#define VIVE_W64_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_w64_mux_prefix(const uint8_t *riff, size_t riff_len, const uint8_t *wave, size_t wave_len,
                         uint8_t *dst, size_t capacity);
bool vive_w64_mux_marker(const uint8_t *guid, size_t guid_len, uint8_t *dst, size_t capacity);
bool vive_w64_mux_extent(uint64_t start, uint64_t pos, uint64_t *pad, uint64_t *field,
                         uint64_t *length, uint64_t *end);
bool vive_w64_mux_fact(uint64_t tag, uint64_t seekable, uint64_t *enabled);
bool vive_w64_mux_pts(uint64_t pts, uint64_t duration, uint64_t minimum, uint64_t maximum,
                      uint64_t old_duration, uint64_t *low, uint64_t *high, uint64_t *last,
                      uint64_t *known);
bool vive_w64_mux_samples(uint64_t minimum, uint64_t maximum, uint64_t last, uint64_t rate,
                          uint64_t num, uint64_t den, uint64_t *result);
bool vive_w64_mux_header(uint64_t context, uint64_t *status);
bool vive_w64_mux_trailer(uint64_t context, uint64_t data, uint64_t seekable);
bool ff_vive_w64_codec_tag(uint64_t context, uint64_t *tag);
bool ff_vive_w64_fact_seekable(uint64_t context, uint64_t *seekable);
bool ff_vive_w64_sample_state(uint64_t context, uint64_t *fact, uint64_t *minimum,
                              uint64_t *maximum, uint64_t *last, uint64_t *rate,
                              uint64_t *num, uint64_t *den);
bool ff_vive_w64_prefix(uint64_t context);
bool ff_vive_w64_begin(uint64_t context, uint64_t kind, uint64_t *start);
bool ff_vive_w64_descriptor(uint64_t context, uint64_t *status);
bool ff_vive_w64_tell(uint64_t context, uint64_t *pos);
bool ff_vive_w64_pad(uint64_t context, uint64_t count);
bool ff_vive_w64_output_seek(uint64_t context, uint64_t target);
bool ff_vive_w64_put64(uint64_t context, uint64_t value);
bool ff_vive_w64_remember(uint64_t context, uint64_t kind, uint64_t start);
bool vive_w64_packet(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_w64_packet_bytes(uint64_t, const uint8_t *, size_t);
bool ff_vive_w64_packet_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_w64_packet_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_w64_packet_no_pts(uint64_t);
#endif
