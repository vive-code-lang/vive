/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KM_SIZE_ADAPTER_H
#define VIVE_J2KM_SIZE_ADAPTER_H

#include "vive_j2k_decoder.h"

static inline Jpeg2000DecoderContext *j2km_size_context(uint64_t ctx)
{
    return (Jpeg2000DecoderContext *)(uintptr_t)ctx;
}

bool ff_vive_j2km_size_image(uint64_t ctx, uint64_t profile, uint64_t width, uint64_t height,
                             uint64_t x, uint64_t y, uint64_t tw, uint64_t th,
                             uint64_t tx, uint64_t ty, uint64_t *bad)
{
    Jpeg2000DecoderContext *s = j2km_size_context(ctx);
    s->avctx->profile = profile;
    s->width = width;
    s->height = height;
    s->image_offset_x = x;
    s->image_offset_y = y;
    s->tile_width = tw;
    s->tile_height = th;
    s->tile_offset_x = tx;
    s->tile_offset_y = ty;
    *bad = av_image_check_size2(width, height, s->avctx->max_pixels, AV_PIX_FMT_NONE, 0, s->avctx) != 0;
    return true;
}

bool ff_vive_j2km_size_count(uint64_t ctx, uint64_t n)
{
    j2km_size_context(ctx)->ncomponents = n;
    return true;
}

bool ff_vive_j2km_size_channel(uint64_t ctx, uint64_t i, uint64_t *definition)
{
    *definition = (uint32_t)j2km_size_context(ctx)->cdef[i];
    return true;
}

bool ff_vive_j2km_size_define(uint64_t ctx, uint64_t i, uint64_t definition)
{
    j2km_size_context(ctx)->cdef[i] = definition;
    return true;
}

bool ff_vive_j2km_size_sample(uint64_t ctx, uint64_t i, uint64_t depth, uint64_t sign,
                              uint64_t dx, uint64_t dy, uint64_t precision)
{
    Jpeg2000DecoderContext *s = j2km_size_context(ctx);
    s->cbps[i] = depth;
    s->sgnd[i] = sign;
    s->cdx[i] = dx;
    s->cdy[i] = dy;
    s->precision = precision;
    return true;
}

bool ff_vive_j2km_size_grid(uint64_t ctx, uint64_t columns, uint64_t rows)
{
    Jpeg2000DecoderContext *s = j2km_size_context(ctx);
    s->numXtiles = columns;
    s->numYtiles = rows;
    return true;
}

bool ff_vive_j2km_size_tiles(uint64_t ctx, uint64_t n, uint64_t *allocated)
{
    Jpeg2000DecoderContext *s = j2km_size_context(ctx);
    s->tile = av_calloc(n, sizeof(*s->tile));
    *allocated = !!s->tile;
    return true;
}

bool ff_vive_j2km_size_tile_components(uint64_t ctx, uint64_t i, uint64_t n, uint64_t *allocated)
{
    Jpeg2000Tile *tile = j2km_size_context(ctx)->tile + i;
    tile->comp = av_calloc(n, sizeof(*tile->comp));
    *allocated = !!tile->comp;
    return true;
}

bool ff_vive_j2km_size_picture(uint64_t ctx, uint64_t width, uint64_t height, uint64_t *status)
{
    *status = (uint32_t)ff_set_dimensions(j2km_size_context(ctx)->avctx, (int32_t)width, (int32_t)height);
    return true;
}

static const enum AVPixelFormat j2km_fallback_formats[] = {
    AV_PIX_FMT_YUVA420P, AV_PIX_FMT_RGB24, AV_PIX_FMT_YA8,
    AV_PIX_FMT_YA16, AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16LE,
};
static const struct {
    const enum AVPixelFormat *formats;
    unsigned count;
} j2km_format_groups[] = {
    { all_pix_fmts, FF_ARRAY_ELEMS(all_pix_fmts) },
    { rgb_pix_fmts, FF_ARRAY_ELEMS(rgb_pix_fmts) },
    { gray_pix_fmts, FF_ARRAY_ELEMS(gray_pix_fmts) },
    { yuv_pix_fmts, FF_ARRAY_ELEMS(yuv_pix_fmts) },
    { xyz_pix_fmts, FF_ARRAY_ELEMS(xyz_pix_fmts) },
    { j2km_fallback_formats, FF_ARRAY_ELEMS(j2km_fallback_formats) },
};

bool ff_vive_j2km_size_formats(uint64_t group, uint64_t *count)
{
    *count = j2km_format_groups[group].count;
    return true;
}

bool ff_vive_j2km_size_candidate(uint64_t group, uint64_t i, uint64_t *format)
{
    *format = j2km_format_groups[group].formats[i];
    return true;
}

bool ff_vive_j2km_size_descriptor(uint64_t format, uint64_t *components, uint64_t *depths,
                                  uint64_t *subsampling, uint64_t *paletted)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(format);
    *components = desc->nb_components;
    *depths = desc->comp[0].depth | (desc->comp[1].depth << 8) |
              (desc->comp[2].depth << 16) | ((uint64_t)desc->comp[3].depth << 24);
    *subsampling = desc->log2_chroma_h | desc->log2_chroma_w << 2;
    *paletted = !!(desc->flags & AV_PIX_FMT_FLAG_PAL);
    return true;
}

bool ff_vive_j2km_size_choose(uint64_t ctx, uint64_t format)
{
    j2km_size_context(ctx)->avctx->pix_fmt = (int32_t)format;
    return true;
}

bool ff_vive_j2km_size_accepted(uint64_t ctx, uint64_t precision)
{
    j2km_size_context(ctx)->avctx->bits_per_raw_sample = precision;
    return true;
}

bool ff_vive_j2km_size_report(uint64_t ctx, uint64_t reason, uint64_t a, uint64_t b)
{
    Jpeg2000DecoderContext *s = j2km_size_context(ctx);
    switch (reason) {
    case 0: av_log(s->avctx, AV_LOG_ERROR, "Insufficient space for SIZ\n"); break;
    case 1: avpriv_request_sample(s->avctx, "Large Dimensions"); break;
    case 2: av_log(s->avctx, AV_LOG_ERROR, "Invalid number of components: %d\n", s->ncomponents); break;
    case 3: avpriv_request_sample(s->avctx, "Support for %d components", (int)a); break;
    case 4: av_log(s->avctx, AV_LOG_ERROR, "Tile offsets are invalid\n"); break;
    case 5: av_log(s->avctx, AV_LOG_ERROR, "image offsets outside image"); break;
    case 6: av_log(s->avctx, AV_LOG_ERROR, "reduction factor with image offsets is not fully implemented"); break;
    case 7: av_log(s->avctx, AV_LOG_ERROR, "Invalid tile dimension %dx%d.\n", s->tile_width, s->tile_height); break;
    case 8: av_log(s->avctx, AV_LOG_ERROR, "Insufficient space for %d components in SIZ\n", (int)a); break;
    case 9: av_log(s->avctx, AV_LOG_ERROR, "Invalid sample separation %d/%d\n", (int)a, (int)b); break;
    case 10:
        av_log(s->avctx, AV_LOG_ERROR,
               "Unknown pix_fmt, profile: %d, colour_space: %d, components: %d, precision: %d\n"
               "cdx[0]: %d, cdy[0]: %d\ncdx[1]: %d, cdy[1]: %d\n"
               "cdx[2]: %d, cdy[2]: %d\ncdx[3]: %d, cdy[3]: %d\n",
               s->avctx->profile, s->colour_space, s->ncomponents, s->precision,
               s->cdx[0], s->cdy[0],
               s->ncomponents > 1 ? s->cdx[1] : 0, s->ncomponents > 1 ? s->cdy[1] : 0,
               s->ncomponents > 2 ? s->cdx[2] : 0, s->ncomponents > 2 ? s->cdy[2] : 0,
               s->ncomponents > 3 ? s->cdx[3] : 0, s->ncomponents > 3 ? s->cdy[3] : 0);
        break;
    }
    return true;
}

static int get_siz(Jpeg2000DecoderContext *s)
{
    uint64_t status, consumed;
    static const int errors[] = { 0, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                                  AVERROR(EINVAL), AVERROR(ENOMEM) };
    av_assert0(vive_j2km_siz((uintptr_t)s, s->g.buffer, bytestream2_get_bytes_left(&s->g),
                             bytestream2_size(&s->g), sizeof(*s->tile), s->reduction_factor,
                             s->avctx->lowres, s->colour_space, s->pal8, s->precision,
                             (uint32_t)s->avctx->pix_fmt, &status, &consumed));
    bytestream2_skipu(&s->g, consumed);
    return status < FF_ARRAY_ELEMS(errors) ? errors[status] : (int32_t)status;
}
#endif
