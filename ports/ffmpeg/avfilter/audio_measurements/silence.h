/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SILENCEDETECT_H
#define VIVE_FFMPEG_SILENCEDETECT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_silence_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_silence_mask(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_silence_frame(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_silence_flush(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vsi_classify(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsi_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsi_forward(uint64_t, uint64_t *);
#endif
