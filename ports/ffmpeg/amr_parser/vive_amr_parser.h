/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMR_PARSER_H
#define VIVE_AMR_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_amr_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint8_t *, size_t);
#endif

#endif
