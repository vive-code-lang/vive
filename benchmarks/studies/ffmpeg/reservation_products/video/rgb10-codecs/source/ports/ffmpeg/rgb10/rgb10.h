/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RGB10_H
#define VIVE_RGB10_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rgb10_geometry(uint64_t width, uint64_t height, uint64_t r10k, uint64_t *pitch, uint64_t *size);
bool vive_rgb10_plane_offset(uint64_t origin, uint64_t cap, uint64_t stride, uint64_t y, uint64_t *at);
bool vive_rgb10_decode_frame(uint64_t job, uint64_t width, uint64_t height, uint64_t kind, uint64_t tag,
                             const uint8_t *extra, size_t n, uint64_t actual, uint64_t readable,
                             uint64_t invalid, uint64_t *result);
bool vive_rgb10_encode_frame(uint64_t job, uint64_t width, uint64_t height, uint64_t kind,
                             uint64_t invalid, uint64_t *result);
bool vive_rgb10_decode_row(const uint8_t *src, size_t n, uint8_t *r, size_t nr, uint8_t *g, size_t ng,
                           uint8_t *b, size_t nb, uint64_t width, uint64_t big, uint64_t host,
                           uint64_t rs, uint64_t gs, uint64_t bs);
bool vive_rgb10_encode_row(const uint8_t *r, size_t nr, const uint8_t *g, size_t ng,
                           const uint8_t *b, size_t nb, uint8_t *dst, size_t n,
                           uint64_t width, uint64_t kind, uint64_t host);
bool vive_rgb10_copy_sample(const uint8_t *src, size_t n, uint64_t at, uint8_t *dst, size_t cap, uint64_t to);
bool vive_encode_packet_padding(uint8_t *owner, size_t n, uint64_t start, uint64_t payload, uint64_t padding);
#endif
bool ff_vive_rgb10_get_frame(uint64_t job, uint64_t *status);
bool ff_vive_rgb10_short_packet(uint64_t job);
bool ff_vive_rgb10_decode_row(uint64_t job, uint64_t y, uint64_t pitch, uint64_t wire,
                              uint64_t rs, uint64_t gs, uint64_t bs);
bool ff_vive_rgb10_get_packet(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_rgb10_encode_row(uint64_t job, uint64_t y, uint64_t pitch);
#endif
