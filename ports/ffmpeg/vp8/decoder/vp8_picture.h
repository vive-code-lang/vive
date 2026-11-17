/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_VP8_PICTURE_H
#define VIVE_VP8_PICTURE_H
#include "vp8_raster.h"

enum { VP8_CONFIG_BYTES = 1230 };
typedef enum { VP8_INVALID, VP8_OK, VP8_NO_MEMORY } VP8Status;
typedef struct {
    size_t w, h, cols, rows, blocks, complete;
    uint8_t *storage, *modes, *y, *u, *v;
} VP8Picture;

typedef struct {
    uint8_t config[VP8_CONFIG_BYTES], parts[64];
    size_t padding;
    uint64_t key, version, show, w, h, offset, size, state, tokens, skip, referenced, color;
} VP8Packet;

typedef struct {
    uint8_t config[VP8_CONFIG_BYTES];
    VP8Picture pictures[5];
    uint64_t refs;
} VP8Video;

bool vp8_picture_crop(const VP8Picture *p, uint8_t *dst, size_t cap, uint64_t *written);
bool vp8_packet_prepare(VP8Packet *p, const uint8_t *prior_config, const uint8_t *src, size_t size, size_t padding, uint64_t discard);
VP8Status vp8_video_step(VP8Video *v, VP8Packet *header, const uint8_t *src, size_t size,
                    uint64_t filter, VP8Picture **frame);
VP8Status vp8_video_packet(VP8Video *video, const uint8_t *src, size_t size,
                           VP8Picture **frame, bool *show);
void vp8_video_clear(VP8Video *video);
#endif
