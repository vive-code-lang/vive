/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_FIFO_H
#define VIVE_AUDIO_FIFO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_audio_layout(uint64_t channels, uint64_t planar, uint64_t line, uint64_t samples,
                       uint64_t *planes, uint64_t *width);
bool vive_audio_planes_new(uint8_t *slots, size_t size, uint64_t count, uint64_t capacity, uint64_t *made);
bool vive_audio_planes_free(uint8_t *slots, size_t size, uint64_t count, uint64_t *released);
bool vive_audio_planes_grow(const uint8_t *slots, size_t size, uint64_t count, uint64_t requested, uint64_t *status);
bool vive_audio_write(const uint8_t *slots, size_t size, uint64_t planes, uint64_t fifo, uint64_t data,
                      uint64_t used, uint64_t allocated, uint64_t width, uint64_t count,
                      uint64_t *after, uint64_t *result);
bool vive_audio_read(const uint8_t *slots, size_t size, uint64_t planes, uint64_t data, uint64_t used,
                     uint64_t width, uint64_t count, uint64_t offset, uint64_t op,
                     uint64_t *after, uint64_t *result);
bool vive_audio_reset(const uint8_t *slots, size_t size, uint64_t planes, uint64_t *after);

bool ff_vive_audio_plane_alloc(uint64_t capacity, uint64_t *handle);
bool ff_vive_audio_plane_free(uint64_t handle);
bool ff_vive_audio_plane_capacity(uint64_t handle, uint64_t *capacity);
bool ff_vive_audio_plane_grow(uint64_t handle, uint64_t inc, uint64_t *status);
bool ff_vive_audio_plane_transfer(uint64_t handle, uint64_t data, uint64_t plane, uint64_t op,
                              uint64_t bytes, uint64_t skip, uint64_t *status);
bool ff_vive_audio_request_grow(uint64_t fifo, uint64_t samples, uint64_t *status);

#endif
