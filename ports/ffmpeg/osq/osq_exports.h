/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OSQ_EXPORTS_H
#define VIVE_FFMPEG_OSQ_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_osq_decode_block(uint64_t job, const uint8_t *src, size_t extent, uint8_t *bits, size_t bits_size,
                           uint8_t *channels, size_t channels_size, uint8_t *left, size_t left_size,
                           uint8_t *right, size_t right_size, uint8_t *state, size_t state_size,
                           uint64_t samples, uint64_t planes, uint64_t *consumed, uint64_t *reason);
bool vive_osq_output_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity,
                           uint64_t samples, uint64_t format, uint64_t depth, uint64_t big);
bool vive_osq_copy(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity);
bool vive_osq_decoder_open(uint64_t job, const uint8_t *extra, size_t extra_size, uint8_t *state,
                           size_t state_size, uint64_t einval, uint64_t invalid, uint64_t enomem,
                           uint64_t *status);
bool vive_osq_decoder_flush(uint8_t *state, size_t state_size);
bool vive_osq_decoder_close(uint64_t job, uint8_t *state, size_t state_size);
bool vive_osq_decoder_receive(uint64_t job, uint8_t *state, size_t state_size, uint8_t *data, size_t extent,
                              uint64_t invalid, uint64_t again, uint64_t eof, uint64_t bug, uint64_t *status);
bool vive_osq_probe(const uint8_t *src, size_t extent, uint64_t max_score, uint64_t *score);
bool vive_osq_read_header(uint64_t job, uint8_t *extra, size_t extra_size,
                          uint64_t invalid, uint64_t enomem, uint64_t *status);
#endif

bool ff_vive_osq_note(uint64_t h, uint64_t event);
bool ff_vive_osq_set_rate(uint64_t h, uint64_t rate);
bool ff_vive_osq_set_channels(uint64_t h, uint64_t channels);
bool ff_vive_osq_set_format(uint64_t h, uint64_t unit, uint64_t depth);
bool ff_vive_osq_allocate(uint64_t h, uint64_t part, uint64_t count, uint64_t *ok);
bool ff_vive_osq_release(uint64_t h, uint64_t part);
bool ff_vive_osq_packet(uint64_t h, uint64_t *present, uint64_t *size);
bool ff_vive_osq_fetch(uint64_t h, uint64_t *status);
bool ff_vive_osq_unref(uint64_t h);
bool ff_vive_osq_append(uint64_t h, uint64_t offset, uint8_t *dst, size_t n);
bool ff_vive_osq_frame(uint64_t h, uint64_t n, uint64_t *status, uint64_t *format);
bool ff_vive_osq_reconstruct(uint64_t h, const uint8_t *src, size_t extent,
                             uint8_t *state, size_t state_size, uint64_t used, uint64_t frames,
                             uint64_t count, uint64_t channels, uint64_t *bytes, uint64_t *status);
bool ff_vive_osq_deliver(uint64_t h, uint64_t ch, uint64_t count, uint64_t frames,
                         uint64_t format, uint64_t depth);
bool ff_vive_osq_avio32(uint64_t h, uint64_t *value);
bool ff_vive_osq_avio_skip(uint64_t h, uint64_t bytes);
bool ff_vive_osq_avio_eof(uint64_t h, uint64_t *ended);
bool ff_vive_osq_new_stream(uint64_t h, uint64_t *ok);
bool ff_vive_osq_read_extra(uint64_t h, uint8_t *dst, size_t n, uint64_t *status);
bool ff_vive_osq_stream_codec(uint64_t h);
bool ff_vive_osq_stream_rate(uint64_t h, uint64_t hz);
bool ff_vive_osq_stream_channels(uint64_t h, uint64_t channels);
bool ff_vive_osq_stream_timing(uint64_t h, uint64_t duration, uint64_t hz);
#endif
