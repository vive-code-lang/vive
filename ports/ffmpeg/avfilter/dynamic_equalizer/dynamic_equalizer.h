/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DYNAMIC_EQUALIZER_H
#define VIVE_FFMPEG_DYNAMIC_EQUALIZER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_de_formats(uint64_t job, uint64_t precision, uint64_t *code);
bool vive_de_config(uint64_t ctx, uint64_t count, uint64_t rate, uint64_t oom, uint64_t *code);
bool vive_de_close(uint64_t ctx, uint64_t count);
bool vive_de_frame(uint64_t job, uint64_t input, uint64_t channels, uint64_t threads, uint64_t writable,
                   uint64_t oom, uint64_t *code);
bool vive_de_slice(uint64_t job, uint64_t channels, uint64_t index, uint64_t threads);
bool vive_de_prepare(const uint8_t *options, size_t options_size, uint8_t *cfg, size_t cfg_size,
                     uint64_t rate, uint64_t width, uint64_t dftype, uint64_t big);
bool vive_de_plane(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint8_t *state,
                   size_t state_size, uint8_t *queue, size_t queue_size, uint8_t *dqueue, size_t dqueue_size,
                   const uint8_t *cfg, size_t cfg_size, uint64_t rate, uint64_t count, uint64_t width,
                   uint64_t mode, uint64_t detection, uint64_t tftype, uint64_t disabled, uint64_t big);

bool vde_channel(uint64_t, uint64_t);
bool vde_channels(uint64_t, uint64_t);
bool vde_formats(uint64_t, uint64_t, uint64_t *);
bool vde_free(uint64_t);
bool vde_output(uint64_t, uint64_t, uint64_t *);
bool vde_queue(uint64_t, uint64_t, uint64_t, uint64_t);
bool vde_release_channels(uint64_t);
bool vde_release_queue(uint64_t, uint64_t, uint64_t);
bool vde_render(uint64_t, uint64_t, uint64_t);
bool vde_send(uint64_t, uint64_t, uint64_t *);
bool vde_workers(uint64_t, uint64_t);
#endif
