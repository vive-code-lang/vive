/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "png_file.h"
#include "vive_core.h"

#include <limits.h>
#include <zlib.h>

static bool inflate_idats(const uint8_t *src, size_t len, size_t compressed_size,
                          uint64_t last_idat_offset, uint8_t *filtered, size_t filtered_size)
{
    uint8_t *compressed = VV_MALLOC(compressed_size);
    if (!compressed)
        return false;
    uint64_t gathered;
    uLong consumed = (uLong)compressed_size;
    uLongf produced = (uLongf)filtered_size;
    bool ok = vive_png_file_collect(src, len, compressed, compressed_size, &gathered) &&
              gathered == compressed_size &&
              uncompress2(filtered, &produced, compressed, &consumed) == Z_OK &&
              produced == filtered_size && consumed >= last_idat_offset;
    VV_FREE(compressed);
    return ok;
}

static bool decode(const uint8_t *src, size_t len, uint8_t *rgba, size_t cap,
                   uint64_t *written, bool ffmpeg)
{
    if (!vv_byte_range_valid(src, len) || !vv_byte_range_valid(rgba, cap) ||
        !vv_byte_range_valid(written, sizeof *written) ||
        vv_byte_ranges_overlap(src, len, rgba, cap) ||
        vv_byte_ranges_overlap(src, len, written, sizeof *written) ||
        vv_byte_ranges_overlap(rgba, cap, written, sizeof *written))
        return false;

    uint64_t width, height, layout, interlace, palette, transparency;
    uint64_t compressed, filtered_size, row_bytes, last_idat;
    if (!vive_png_file_plan(src, len, &width, &height, &layout, &interlace, &palette, &transparency,
                            &compressed, &filtered_size, &row_bytes, &last_idat))
        return false;

    /* The checked plan bounds the pixel count and row size. */
    uint64_t pixel_bytes = width * height * 4;
    if (pixel_bytes > cap || row_bytes > SIZE_MAX - pixel_bytes ||
        compressed > SIZE_MAX || compressed > ULONG_MAX ||
        filtered_size > SIZE_MAX || filtered_size > ULONG_MAX)
        return false;

    uint8_t *filtered = VV_MALLOC((size_t)filtered_size);
    if (!filtered)
        return false;
    if (!inflate_idats(src, len, (size_t)compressed, last_idat, filtered, (size_t)filtered_size)) {
        VV_FREE(filtered);
        return false;
    }

    size_t pixels = (size_t)pixel_bytes, stride = (size_t)row_bytes;
    uint8_t *scratch = VV_MALLOC(pixels + stride);
    bool ok = false;
    if (scratch) {
        uint64_t rendered;
        ok = vive_png_file_render(src, len, filtered, (size_t)filtered_size, scratch, stride,
                                  scratch + stride, pixels,
                                  width, height, layout, interlace, palette, transparency, ffmpeg, &rendered) &&
             rendered == pixels;
        if (ok) {
            memcpy(rgba, scratch + stride, pixels);
            *written = rendered;
        }
    }
    VV_FREE(scratch);
    VV_FREE(filtered);
    return ok;
}

bool vive_png_file_decode(const uint8_t *src, size_t len, uint8_t *rgba, size_t cap,
                          uint64_t *written)
{
    return decode(src, len, rgba, cap, written, false);
}

bool vive_png_file_decode_ffmpeg(const uint8_t *src, size_t len, uint8_t *rgba, size_t cap,
                                 uint64_t *written)
{
    return decode(src, len, rgba, cap, written, true);
}
