/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLAC_PICTURE_ABI_H
#define VIVE_FLAC_PICTURE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_flac_picture_write(const uint8_t *comment, size_t comment_size,
                             const uint8_t *title, size_t title_size,
                             const uint8_t *packet, size_t packet_size,
                             uint64_t sink, uint64_t codec, uint64_t png,
                             uint64_t width, uint64_t height, uint64_t depth, uint64_t attached,
                             uint64_t *next, uint64_t *type, uint64_t *block, uint64_t *status);
#endif
bool ff_vive_flac_picture_mime(uint64_t index, uint64_t *codec, uint64_t *length);
bool ff_vive_flac_picture_put_mime(uint64_t sink, uint64_t index);
bool ff_vive_flac_picture_put_u32(uint64_t sink, uint64_t value);
bool ff_vive_flac_picture_put_data(uint64_t sink, const uint8_t *data, size_t size);
#endif
