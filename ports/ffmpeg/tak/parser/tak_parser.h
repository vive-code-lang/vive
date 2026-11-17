/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TAK_PARSER_H
#define VIVE_FFMPEG_TAK_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tak_sync(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_tak_parser(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tak_append(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tak_candidate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tak_probe_header(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_tak_probe_crc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_tak_parser_metadata(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_tak_deliver(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_tak_parser_overread(uint64_t, uint64_t);
#endif
