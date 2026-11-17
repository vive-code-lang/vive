/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IMGUTILS_COLOR_H
#define VIVE_IMGUTILS_COLOR_H
#include "imgutils_color_api.h"

typedef struct FFViveImageColor {
    uint8_t *const *data;
    const ptrdiff_t *stride;
} FFViveImageColor;

bool ff_vive_img_color_live_row(uint64_t raw, uint64_t plane, uint64_t address, uint64_t width,
                                const uint8_t *pattern, size_t unit, uint64_t *pitch)
{
    const FFViveImageColor *job = (const void *)(uintptr_t)raw;
    if (!vive_img_color_rows(pattern, unit, (uint8_t *)(uintptr_t)address, width, 0, 0, width, 1, 0, 0))
        return false;
    *pitch = (uint64_t)(int64_t)job->stride[plane];
    return true;
}

bool ff_vive_img_color_plane(uint64_t raw, uint64_t plane, uint64_t width, uint64_t rows,
                             const uint8_t *pattern, size_t unit)
{
    const FFViveImageColor *job = (const void *)(uintptr_t)raw;
    uintptr_t first = (uintptr_t)job->data[plane];
    uintptr_t cell = (uintptr_t)&job->stride[plane];
    ptrdiff_t pitch = job->stride[plane];
    size_t spacing = pitch < 0 ? 0 - (size_t)pitch : (size_t)pitch;
    if (!spacing || rows - 1 <= (SIZE_MAX - width) / spacing) {
        size_t gap = (rows - 1) * spacing;
        size_t start = pitch < 0 ? gap : 0;
        uintptr_t base = first - start;
        size_t extent = gap + width;
        if (rows == 1 || (cell < base ? base - cell >= sizeof(pitch) : cell - base >= extent))
            return vive_img_color_rows(pattern, unit, (uint8_t *)base, extent, start, (uint64_t)(int64_t)pitch,
                                       width, rows, 0, 0);
    }
    return vive_img_color_rows(pattern, unit, NULL, 0, first, 0, width, rows, raw, plane);
}

static int image_color_fill(uint8_t *const data[4], const ptrdiff_t pitch[4],
                            enum AVPixelFormat format, const uint32_t color[4],
                            int black, enum AVColorRange range, int width, int height)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(format);
    FFViveImageColor job = { data, pitch };
    uint8_t bank[132];
    return vive_img_color_fill(VIVE_IMAGE_COMPONENTS(desc),
                               offsetof(AVComponentDescriptor, plane), offsetof(AVComponentDescriptor, step),
                               offsetof(AVComponentDescriptor, offset), offsetof(AVComponentDescriptor, shift),
                               offsetof(AVComponentDescriptor, depth), (const uint8_t *)color,
                               color && desc ? desc->nb_components * sizeof(*color) : 0, bank, sizeof(bank),
                               desc ? desc->nb_components : 0, (uint64_t)(int64_t)av_pix_fmt_count_planes(format),
                               desc ? desc->flags : 0, desc ? desc->log2_chroma_w : 0,
                               desc ? desc->log2_chroma_h : 0, format == AV_PIX_FMT_MONOWHITE,
                               range == AVCOL_RANGE_JPEG, black, (uint32_t)width, (uint64_t)(int64_t)height,
                               (uintptr_t)&job, data != NULL) ? 0 : AVERROR(EINVAL);
}
int av_image_fill_color(uint8_t *const data[4], const ptrdiff_t pitch[4], enum AVPixelFormat format,
                        const uint32_t color[4], int width, int height, int flags)
{
    return image_color_fill(data, pitch, format, color, 0, AVCOL_RANGE_UNSPECIFIED, width, height);
}
int av_image_fill_black(uint8_t *const data[4], const ptrdiff_t pitch[4], enum AVPixelFormat format,
                        enum AVColorRange range, int width, int height)
{
    return image_color_fill(data, pitch, format, NULL, 1, range, width, height);
}
#endif
