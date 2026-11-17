/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_AUDIO_DECODE_H
#define VIVE_FFPLAY_AUDIO_DECODE_H
#include <stdint.h>
#include <stdbool.h>
bool vive_play_audio_decode_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_play_audio_synchronize(uint64_t, uint64_t, uint64_t *);
bool vive_play_audio_capacity(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
