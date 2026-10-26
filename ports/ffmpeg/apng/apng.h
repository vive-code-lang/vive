/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_APNG_H
#define VIVE_APNG_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct ApngFrame {
    uint64_t width, height, x, y;
    uint64_t delay_num, delay_den, dispose, blend;
    uint64_t pts, duration; /* 1/100000 second units */
};

/* Check the container, exposing the canvas and the stored total play count
 * (zero means infinite). Raster decoding is deferred until apng_decode. */
bool vive_apng_info(const uint8_t *src, size_t len, uint64_t *width,
                    uint64_t *height, uint64_t *frames, uint64_t *plays);

/* One play, as contiguous full-canvas RGBA8 frames. Optional timing has one
 * entry per frame. On failure all caller outputs retain their prior values. */
bool apng_decode(const uint8_t *src, size_t len, uint8_t *rgba, size_t capacity,
                 struct ApngFrame *timing, size_t timing_slots, uint64_t *written);

/* Each patch supplies unassociated RGBA8 samples for its frame rectangle.
 * The optional poster is a full canvas outside the animation. The stream
 * starts after all rectangles, timing fields and raw planes are validated. */
struct ApngPatch {
    const uint8_t *rgba;
    size_t size;
    struct ApngFrame frame;
};
bool apng_encode(FILE *output, uint64_t width, uint64_t height, uint64_t plays,
                 const struct ApngPatch *patches, size_t count,
                 const uint8_t *poster, size_t poster_size, unsigned pred, bool adam7);

#endif
