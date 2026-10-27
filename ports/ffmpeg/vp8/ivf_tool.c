/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "codec.h"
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
    if (!frames || keys != frames || pixels > SIZE_MAX)
        return false;
    uint8_t *image = malloc(pixels ? pixels : 1);
    if (!image)
        return false;
    size_t used = 0;
    while (pos < size) {
        uint64_t pts, data, n, next, key, ver, show, off, part, got;
        if (!vive_vp8_ivf_packet(src, size, pos, &pts, &data, &n, &next) ||
            !vive_vp8_header(src + data, n, &key, &ver, &show, &w, &h, &off, &part))
            break;
        size_t frame_size = w * h + 2 * ((w + 1) / 2) * ((h + 1) / 2);
        uint8_t *hidden = show ? NULL : malloc(frame_size);
        bool ok = (show || hidden) &&
                  vp8_decode_key(src + data, n, show ? image + used : hidden,
                                 show ? pixels - used : frame_size, &got);
        free(hidden);
        if (!ok)
            break;
        if (show)
            used += got;
        pos = next;
    }
    if (pos != size || used != pixels) {
        free(image);
        return false;
    }
    *out = image;
    *written = used;
    return true;
}
