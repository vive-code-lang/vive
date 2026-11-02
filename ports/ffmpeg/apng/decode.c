/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "apng.h"
#include "../png_file.h"
#include "vive_core.h"

bool vive_apng_plan(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_apng_frame(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                     uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_apng_static(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_apng_reset(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_apng_mode(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_apng_compose(uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t *);

struct Images {
    const uint8_t *src;
    size_t len;
    uint8_t *png, *patch;
    uint64_t palette, transparency;
};

static bool raster(const struct Images *images, uint64_t start, uint64_t end,
                   uint64_t width, uint64_t height)
{
    uint64_t size, decoded;
    size_t pixels = width * height * 4;
    return vive_apng_static(images->src, images->len, images->png, images->len,
                            start, end, width, height, images->palette, images->transparency, &size) &&
           vive_png_file_decode_ffmpeg(images->png, size, images->patch, pixels, &decoded) &&
           decoded == pixels;
}

bool apng_decode(const uint8_t *src, size_t len, uint8_t *rgba, size_t capacity,
                 struct ApngFrame *timing, size_t timing_slots, uint64_t *written)
{
    if (timing_slots > SIZE_MAX / sizeof *timing)
        return false;
    size_t timing_bytes = timing_slots * sizeof *timing;
    if (!vv_byte_range_valid(src, len) || !vv_byte_range_valid(rgba, capacity) ||
        !vv_byte_range_valid(timing, timing_bytes) || !vv_byte_range_valid(written, sizeof *written) ||
        vv_byte_ranges_overlap(src, len, rgba, capacity) || vv_byte_ranges_overlap(src, len, timing, timing_bytes) ||
        vv_byte_ranges_overlap(src, len, written, sizeof *written) || vv_byte_ranges_overlap(rgba, capacity, timing, timing_bytes) ||
        vv_byte_ranges_overlap(rgba, capacity, written, sizeof *written) ||
        vv_byte_ranges_overlap(timing, timing_bytes, written, sizeof *written))
        return false;

    struct Images images = {.src = src, .len = len};
    uint64_t width, height, frames, plays, control, idat, idat_end, clear;
    if (!vive_apng_plan(src, len, &width, &height, &frames, &plays, &control, &idat, &idat_end,
                        &images.palette, &images.transparency, &clear))
        return false;
    size_t stride = width * height * 4;
    if (frames > capacity / stride || (timing && frames > timing_slots))
        return false;

    size_t total = frames * stride;
    images.png = VV_MALLOC(len);
    images.patch = VV_MALLOC(stride);
    uint8_t *canvas = VV_MALLOC(stride), *output = VV_MALLOC(total);
    struct ApngFrame *clock = timing ? VV_MALLOC(frames * sizeof *clock) : NULL;
    uint64_t reset;
    bool ok = images.png && images.patch && canvas && output && (!timing || clock) &&
              vive_apng_reset(canvas, stride, clear, &reset);
    if (ok && idat < control)
        ok = raster(&images, idat, idat_end, width, height); /* validate the hidden poster */

    uint64_t pts = 0;
    for (size_t i = 0; ok && i < frames; ++i) {
        struct ApngFrame frame = {.pts = pts};
        uint64_t next, delay, ops, effective, shown;
        ok = vive_apng_frame(src, len, control, &next, &frame.width, &frame.height, &frame.x,
                             &frame.y, &delay, &ops, &frame.duration) &&
             vive_apng_mode(src, len, i == 0, width, height, frame.width, frame.height, ops, clear, &effective) &&
             raster(&images, control + 38, next, frame.width, frame.height) &&
             vive_apng_compose(canvas, stride, images.patch, frame.width * frame.height * 4,
                               output + i * stride, stride, width, height, frame.width, frame.height,
                               frame.x, frame.y, effective, clear, &shown) && shown == stride &&
             frame.duration <= UINT64_MAX - pts;
        if (ok) {
            frame.delay_num = delay >> 16;
            frame.delay_den = delay & 65535;
            frame.dispose = ops >> 8;
            frame.blend = ops & 255;
            if (clock) clock[i] = frame;
            pts += frame.duration;
            control = next;
        }
    }
    if (ok) {
        memcpy(rgba, output, total);
        if (clock) memcpy(timing, clock, frames * sizeof *clock);
        *written = total;
    }
    VV_FREE(clock);
    VV_FREE(output);
    VV_FREE(canvas);
    VV_FREE(images.patch);
    VV_FREE(images.png);
    return ok;
}
