/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP4_CHNL_H
#define VIVE_MP4_CHNL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct AVFormatContext;
struct AVIOContext;
struct AVStream;
struct AVChannelLayout;

bool ff_vive_chnl_field(uint64_t io, uint64_t width, uint64_t *value);
bool ff_vive_chnl_layout_log(uint64_t io, uint64_t config);
bool ff_vive_chnl_skip_coordinates(uint64_t io);

bool vive_mp4_chnl_read(uint64_t io, uint64_t header, const uint8_t *registry, size_t registry_size,
                        const uint8_t *positions, size_t positions_size, uint8_t *rows, size_t row_bytes,
                        uint8_t *warnings, size_t warning_bytes,
                        uint64_t channels, uint64_t stride, uint64_t big, uint64_t unknown,
                        uint64_t *layout, uint64_t *objects, uint64_t *diag);
bool vive_mp4_chnl_write(const uint8_t *registry, size_t registry_size, const uint8_t *positions, size_t positions_size,
                         const uint8_t *ids, size_t ids_size, uint8_t *dst, size_t capacity,
                         uint64_t channels, uint64_t big, uint64_t *used);

int ff_vive_chnl_read(struct AVFormatContext *s, struct AVIOContext *pb, struct AVStream *st);
int ff_vive_chnl_write(struct AVFormatContext *s, struct AVIOContext *pb, const struct AVChannelLayout *layout);
#endif
