/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_AUDIO_H
#define VIVE_FFPLAY_AUDIO_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffplay_audio_different(uint64_t first,uint64_t channels,uint64_t second,uint64_t other,uint64_t *different);
bool vive_ffplay_audio_filters(uint64_t graph,uint64_t force,uint64_t nomem,uint64_t *status);
bool vive_ffplay_audio_thread(uint64_t thread,uint64_t again,uint64_t eof,uint64_t nomem,uint64_t *status);
bool vive_ffplay_audio_device(uint64_t device,uint64_t requested,uint64_t s16,uint64_t minimum,uint64_t callbacks,uint64_t *status);
#endif
