/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RAWENC_FORMAT_H
#define VIVE_RAWENC_FORMAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_rawenc_data_streams(uint64_t, uint64_t *);
bool vive_rawenc_packet(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rawenc_write_range(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rawenc_avio_write(uint64_t, uint64_t, uint64_t);
#endif
