/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPEG12_PARSER_H
#define VIVE_FFMPEG_MPEG12_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpeg12_frame(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mpeg12_headers(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
#endif
#endif
