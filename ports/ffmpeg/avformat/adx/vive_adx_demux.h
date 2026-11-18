/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADX_DEMUX_H
#define VIVE_ADX_DEMUX_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>

bool vive_cri_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cri_read_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_cri_read_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cri_new_stream(uint64_t format, uint64_t *stream);
bool ff_vive_cri_word(uint64_t format, uint64_t *value);
bool ff_vive_cri_store_header_size(uint64_t format, uint64_t size);
bool ff_vive_cri_relative_seek(uint64_t format, uint64_t offset);
bool ff_vive_cri_load_extra(uint64_t format, uint64_t size, uint64_t *rc, uint64_t *length);
bool ff_vive_cri_copy_extra(uint64_t format, uint8_t *dst, size_t size);
bool ff_vive_cri_rate(uint64_t format, uint64_t rate);
bool ff_vive_cri_channels(uint64_t format, uint64_t channels);
bool ff_vive_cri_log(uint64_t format, uint64_t kind, uint64_t detail);
bool ff_vive_cri_bitrate(uint64_t format, uint64_t value);
bool ff_vive_cri_configure(uint64_t format, uint64_t stream, uint64_t codec, uint64_t numerator, uint64_t rate);
bool ff_vive_cri_raw_partial(uint64_t format, uint64_t packet, uint64_t *rc);
bool ff_vive_cri_end(uint64_t format, uint64_t *ended);
bool ff_vive_cri_packet_position(uint64_t format, uint64_t packet);
bool ff_vive_cri_packet_data(uint64_t format, uint64_t packet, uint64_t size, uint64_t *rc, uint64_t *position);
bool ff_vive_cri_trim(uint64_t packet, uint64_t size);
bool ff_vive_cri_stamp(uint64_t packet, uint64_t pts, uint64_t duration);
#endif
