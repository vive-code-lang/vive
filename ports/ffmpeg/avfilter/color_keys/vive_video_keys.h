/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VIDEO_KEYS_H
#define VIVE_FFMPEG_VIDEO_KEYS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_key_chroma_color(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_key_chroma_pixel(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *);
bool vive_key_chroma_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t);
bool vive_key_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_key_hold_row(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_key_hold_shared_row(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_key_plane_extent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_key_rgb_row(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t);
bool vive_key_slice(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vkeys_process_row(uint64_t, uint64_t, uint8_t *, size_t);
bool vkeys_execute(uint64_t, uint64_t, uint64_t *);
bool vkeys_serial_slice(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vkeys_publish(uint64_t, uint64_t, uint64_t *);
#endif
