/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_PCM24_EXPORTS_H
#define VIVE_FFMPEG_PCM24_EXPORTS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool vive_pcm24_bulk(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
vive_pcm24_bulk vive_decode_s24be;
vive_pcm24_bulk vive_encode_s24be;

#endif
