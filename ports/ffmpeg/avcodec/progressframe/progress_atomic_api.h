/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PROGRESS_ATOMIC_API_H
#define VIVE_FFMPEG_PROGRESS_ATOMIC_API_H
#include <stdint.h>
#include <stdbool.h>

bool ff_vp_load(uint64_t address, uint64_t acquire, uint64_t *value);
bool ff_vp_publish(uint64_t address, uint64_t value);
bool ff_vp_lock(uint64_t mutex);
bool ff_vp_unlock(uint64_t mutex);
bool ff_vp_wait(uint64_t cond, uint64_t mutex);
bool ff_vp_broadcast(uint64_t cond);
#endif
