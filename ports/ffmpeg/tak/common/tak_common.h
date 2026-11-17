/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TAK_COMMON_H
#define VIVE_TAK_COMMON_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tak_crc(const uint8_t *, size_t, uint64_t *);
bool ff_vive_tak_checksum24(const uint8_t *, size_t, uint64_t *);
typedef bool FFViveTAKHeader(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t *, uint64_t *);
FFViveTAKHeader vive_tak_streaminfo, vive_tak_frame_header;
#endif
