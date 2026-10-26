/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_VOLUME_H
#define VIVE_FFMPEG_VOLUME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_volume_s16le(uint8_t *plane, size_t bytes, uint64_t gain_q8, uint64_t *written);
#endif
