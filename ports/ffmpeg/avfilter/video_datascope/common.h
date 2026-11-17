/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg datascope, Copyright (c) 2016 Paul B Mahol. */
#include "video_datascope.h"

typedef struct {
    FFDrawContext *draw;
    AVFrame *input, *output;
    FFDrawColor *palette[10];
    AVFilterContext *ctx;
} VDSPicture;

static VDSPicture *vds_picture(uint64_t job)
{
    return (VDSPicture *)(uintptr_t)job;
}

bool vds_shifts(uint64_t job, uint64_t p, uint64_t *hs, uint64_t *vs)
{
    FFDrawContext *draw = vds_picture(job)->draw;
    *hs = draw->hsub[p];
    *vs = draw->vsub[p];
    return true;
}

bool vds_sampling(uint64_t job, uint64_t p, uint64_t y, uint64_t offset,
                  uint64_t lanes, uint64_t wide, uint64_t *value)
{
    AVFrame *frame = vds_picture(job)->input;
    AVBufferRef *storage = av_frame_get_plane_buffer(frame, p);
    const uint8_t *row = frame->data[p] + (ptrdiff_t)y * frame->linesize[p];
    return vive_datascope_samples(storage->data, storage->size,
                                  (size_t)(row - storage->data) + offset, lanes, wide, value);
}

bool vds_save_color(uint64_t job, uint64_t p, uint64_t i, uint64_t wide, uint64_t value)
{
    VDSPicture *pic = vds_picture(job);
    FFDrawColor *color = pic->palette[4];
    if (wide)
        color->comp[p].u16[i] = value;
    else
        color->comp[p].u8[i] = value;
    return true;
}

bool vds_flip_plane(uint64_t job, uint64_t plane, uint64_t wide)
{
    VDSPicture *pic = vds_picture(job);
    FFDrawColor *color = pic->palette[4], *reverse = pic->palette[5];
    return vive_datascope_reverse(color->comp[plane].u8, sizeof(color->comp[plane]),
                                  reverse->comp[plane].u8, sizeof(reverse->comp[plane]),
                                  pic->draw->desc->comp[plane].depth, wide, HAVE_BIGENDIAN);
}

bool vds_glyph(uint64_t job, uint64_t ink, uint64_t character, uint64_t x, uint64_t y)
{
    VDSPicture *pic = vds_picture(job);
    AVFrame *out = pic->output;
    ff_blend_mask(pic->draw, pic->palette[ink], out->data, out->linesize,
                  out->width, out->height, avpriv_cga_font_get() + character * 8,
                  1, 8, 8, 0, 0, x, y);
    return true;
}

bool vds_fill(uint64_t job, uint64_t ink, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VDSPicture *pic = vds_picture(job);
    ff_fill_rectangle(pic->draw, pic->palette[ink], pic->output->data, pic->output->linesize,
                      x, y, w, h);
    return true;
}

bool vds_pixel(uint64_t job, uint64_t x, uint64_t y, uint64_t invert, uint64_t *values)
{
    VDSPicture *pic = vds_picture(job);
    FFDrawContext *d = pic->draw;
    int wide = d->desc->comp[0].depth > 8;
    pic->palette[4]->rgba[3] = 255;
    if (!vive_datascope_pick(job, x, y, d->nb_planes, d->pixelstep[0], wide, values))
        return false;
    if (invert) {
        pic->palette[5]->rgba[3] = 255;
        return vive_datascope_flip(job, d->nb_planes, wide);
    }
    return true;
}
