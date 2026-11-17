/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RAW_DEMUX_H
#define VIVE_RAW_DEMUX_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_raw_mjpeg_probe(const uint8_t *src, size_t size, const uint8_t *multipart, size_t length,
                          uint64_t extension, uint64_t *score);
bool vive_raw_partial_packet(uint64_t io, uint64_t packet, uint64_t requested, uint64_t *result);
bool vive_raw_stream_header(uint64_t media, uint64_t rate_num, uint64_t rate_den, uint64_t *parse,
                            uint64_t *start, uint64_t *avg_num, uint64_t *avg_den, uint64_t *wrap, uint64_t *clock);
bool ff_vive_raw_allocate(uint64_t packet, uint64_t size, uint64_t *status);
bool ff_vive_raw_fill(uint64_t io, uint64_t packet, uint64_t size, uint64_t stream, uint64_t *status);
bool ff_vive_raw_shrink(uint64_t packet, uint64_t size);
bool ff_vive_raw_release(uint64_t packet);
#endif
