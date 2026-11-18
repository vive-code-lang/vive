/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "codec.h"
#include "decoder/vp8_picture.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

bool vive_vp8_ivf_info(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *);
bool vive_vp8_ivf_count(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp8_ivf_packet(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

bool vp8_ivf_output(const uint8_t *src, size_t size, bool info, uint8_t **out, uint64_t *written)
{
    uint64_t w, h, rate, scale, declared, pos, frames, keys, visible, first, last, pixels;
    if (!vive_vp8_ivf_info(src, size, &w, &h, &rate, &scale, &declared, &pos) ||
        !vive_vp8_ivf_count(src, size, pos, w, h, &frames, &keys, &visible, &first, &last, &pixels))
        return false;
    if (info) {
        char *line = malloc(512);
        if (!line)
            return false;
        int n = snprintf(line, 512, "{\"width\":%"PRIu64",\"height\":%"PRIu64",\"rate\":%"PRIu64
                         ",\"scale\":%"PRIu64",\"declared\":%"PRIu64",\"packets\":%"PRIu64
                         ",\"keyframes\":%"PRIu64",\"shown\":%"PRIu64",\"first_pts\":%"PRId64
                         ",\"last_pts\":%"PRId64",\"visible_bytes\":%"PRIu64"}\n",
                         w, h, rate, scale, declared, frames, keys, visible, (int64_t)first, (int64_t)last, pixels);
        if (n < 0 || n >= 512) {
            free(line);
            return false;
        }
        *out = (uint8_t *)line;
        *written = n;
        return true;
    }
    if (!frames || pixels > SIZE_MAX)
        return false;
    uint8_t *image = malloc(pixels ? pixels : 1);
    if (!image)
        return false;
    VP8Video video = { .refs = UINT32_MAX };
    size_t used = 0;
    while (pos < size) {
        uint64_t pts, data, n, next, got;
        bool show;
        VP8Picture *picture;
        if (!vive_vp8_ivf_packet(src, size, pos, &pts, &data, &n, &next) ||
            vp8_video_packet(&video, src + data, n, &picture, &show) != VP8_OK)
            break;
        if (show) {
            if (!vp8_picture_crop(picture, image + used, pixels - used, &got))
                break;
            used += got;
        }
        pos = next;
    }
    vp8_video_clear(&video);
    if (pos != size || used != pixels) {
        free(image);
        return false;
    }
    *out = image;
    *written = used;
    return true;
}
