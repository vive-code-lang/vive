/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_PARSER_H
#define VIVE_AVC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "avc_mmco_api.h"
#include "avc_slice_api.h"
#include "avc_packet.h"
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_frame_end(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
