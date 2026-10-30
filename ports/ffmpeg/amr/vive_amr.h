/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVFORMAT_VIVE_AMR_H
#define AVFORMAT_VIVE_AMR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_amr_probe(const uint8_t *, size_t, uint64_t *);
bool vive_amrnb_probe(const uint8_t *, size_t, uint64_t *);
bool vive_amrwb_probe(const uint8_t *, size_t, uint64_t *);
bool vive_amr_header(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *);
bool vive_amr_stream_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_amr_write_magic(uint64_t, uint8_t *, size_t, uint64_t *);
#endif

#endif
