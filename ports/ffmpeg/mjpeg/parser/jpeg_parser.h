/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_JPEG_PARSER_H
#define VIVE_FFMPEG_JPEG_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_jpeg_parser_commit(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jpeg_parser_combine(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_jpeg_parser_boundary(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_jpeg_parser_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *);
#endif
