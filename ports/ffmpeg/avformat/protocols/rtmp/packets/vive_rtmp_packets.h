/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_RTMP_PACKETS_H
#define FFMPEG_VIVE_RTMP_PACKETS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_amf_write_scalar(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_amf_write_text(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_amf_read_scalar(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_amf_read_text(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_amf_text_matches(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_amf_tag_size(const uint8_t *, size_t, uint64_t *);
bool vive_amf_field(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_amf_dump_packet(uint64_t, const uint8_t *, size_t, uint64_t, uint8_t *, size_t);
bool ff_vive_amf_trace_value(uint64_t, uint64_t, uint64_t);
bool ff_vive_amf_trace_text(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_amf_number_text(uint64_t, uint8_t *, size_t);
bool vive_rtmp_packet_reserve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmp_packet_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmp_packet_write(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rtmp_packet_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_set(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_history(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rtmppkt_field(uint64_t, uint64_t);
bool ff_vive_rtmppkt_save(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_write_header(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_rtmppkt_write_data(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_read_header(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_capacity(uint64_t, uint64_t *);
bool ff_vive_rtmppkt_mismatch(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_destroy(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_mark(uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_resume(uint64_t, uint64_t);
bool ff_vive_rtmppkt_cursor(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rtmppkt_read_data(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rtmppkt_park(uint64_t, uint64_t);
#endif
