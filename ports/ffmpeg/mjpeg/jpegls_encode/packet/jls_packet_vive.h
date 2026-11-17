/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_PACKET_H
#define VIVE_JLS_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_packet_capacity(uint64_t bits, uint64_t components, uint64_t padding,
                              uint64_t *size);
bool vive_jls_packet_write(const uint8_t *scan, size_t scan_size,
                           uint8_t *packet, size_t capacity,
                           uint64_t bits, uint64_t width, uint64_t height,
                           uint64_t components, uint64_t precision, uint64_t near,
                           uint64_t depth, uint64_t maxval, uint64_t t1,
                           uint64_t t2, uint64_t t3, uint64_t reset,
                           uint64_t *used);
#endif
#endif
