/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_IMA_WAV_H
#define VIVE_FFMPEG_IMA_WAV_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_decode_ima_wav_plane(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t channels, uint64_t channel, uint64_t *written);

#endif
