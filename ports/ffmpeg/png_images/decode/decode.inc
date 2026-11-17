/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_png_decoder.h>
#include <vive_png_decoder_planes.h>
#include <vive_png_previous_planes.h>
#include <value-results/vive_png_registered_frame_box.h>

typedef struct DecodedPNGView {
    uint8_t *base;
    size_t size, first;
    int64_t pitch;
} DecodedPNGView;

static void png_view(const AVFrame *p, size_t width, int height, DecodedPNGView *view)
{
    int64_t pitch = p->linesize[0];
    size_t travel = (size_t)(height-1) * (pitch < 0 ? -pitch : pitch);
    view->first = pitch < 0 ? travel : 0;
    view->base = p->data[0] - view->first;
    view->size = travel + width;
    view->pitch = pitch;
}

static int png_output_view(const AVFrame *p, const AVPacket *pkt, DecodedPNGView *view)
{
    uint64_t low, step;
    int width = av_image_get_linesize(p->format, p->width, 0);
    if (width < 0)
        return width;
    int ret = ff_vive_bind_decoder_plane(p, 0, pkt, ff_vive_decoder_packet_readable(pkt, ff_vive_packet_available(pkt)),
                                         width, p->height, vive_png_decoder_writable, &low, &step);
    if (ret < 0)
        return ret;
    png_view(p, width, p->height, view);
    return 0;
}

static int png_checked_plte(PNGDecContext *s, const GetByteContext *gb)
{
    if (!vive_png_registered_palette(gb->buffer, bytestream2_get_bytes_left(gb),
                                     (uint8_t *)s->palette, sizeof(s->palette), !HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    s->hdr_state |= PNG_PLTE;
    return 0;
}

static int png_checked_trns(PNGDecContext *s, const GetByteContext *gb)
{
    if (!vive_png_registered_trns(gb->buffer, bytestream2_get_bytes_left(gb),
            (uint8_t *)s->palette, sizeof(s->palette), s->transparent_color_be, sizeof(s->transparent_color_be),
            s->bit_depth, s->color_type, !!(s->hdr_state & PNG_IHDR), !!(s->pic_state & PNG_IDAT),
            !!(s->hdr_state & PNG_PLTE), !HAVE_BIGENDIAN))
        return AVERROR_INVALIDDATA;
    s->has_trns = 1;
    return 0;
}

static int png_checked_fctl(AVCodecContext *avctx, PNGDecContext *s, GetByteContext *gb)
{
    int opaque = !s->has_trns && (avctx->pix_fmt == AV_PIX_FMT_RGB24 || avctx->pix_fmt == AV_PIX_FMT_RGB48BE ||
             avctx->pix_fmt == AV_PIX_FMT_GRAY8 || avctx->pix_fmt == AV_PIX_FMT_GRAY16BE || avctx->pix_fmt == AV_PIX_FMT_MONOBLACK);
    struct vive_png_registered_frame_box_result f = vive_png_registered_frame_box(gb->buffer,
            bytestream2_get_bytes_left(gb), s->width, s->height, !!(s->hdr_state & PNG_IHDR),
            !!(s->pic_state & PNG_IDAT), !!s->last_picture.f, opaque);
    if (!f.ok)
        return AVERROR_INVALIDDATA;
    s->cur_w = f.out_w;
    s->cur_h = f.out_h;
    s->x_offset = f.out_left;
    s->y_offset = f.out_top;
    s->dispose_op = f.out_dispose;
    s->blend_op = f.out_blend;
    return 0;
}

static int png_checked_unpack(PNGDecContext *s, AVFrame *p, const AVPacket *pkt)
{
    DecodedPNGView v;
    int ret = png_output_view(p, pkt, &v);
    if (ret < 0)
        return ret;
    return vive_png_registered_unpack(v.base, v.size, v.first, v.pitch, s->width, s->height,
            s->bits_per_pixel, s->color_type == PNG_COLOR_TYPE_PALETTE) ? 0 : AVERROR_INVALIDDATA;
}

static int png_checked_alpha(AVCodecContext *avctx, PNGDecContext *s, AVFrame *p, const AVPacket *pkt)
{
    DecodedPNGView v;
    const int palette = s->color_type == PNG_COLOR_TYPE_PALETTE;
    if (palette ? avctx->codec_id != AV_CODEC_ID_APNG : !s->has_trns)
        return 0;
    int ret = png_output_view(p, pkt, &v);
    if (ret < 0)
        return ret;
    bool ok = palette ? vive_png_registered_palette_rgba((const uint8_t *)s->palette, sizeof(s->palette),
                  v.base, v.size, v.first, v.pitch, s->width, s->height, !HAVE_BIGENDIAN)
                      : vive_png_registered_transparency(s->transparent_color_be, sizeof(s->transparent_color_be),
                  v.base, v.size, v.first, v.pitch, s->width, s->height, s->bpp, s->bit_depth);
    return ok ? 0 : AVERROR_INVALIDDATA;
}

static int png_checked_previous(AVCodecContext *avctx, PNGDecContext *s, AVFrame *p, const AVPacket *pkt)
{
    const AVFrame *last = s->last_picture.f;
    DecodedPNGView previous, current;
    int animated = avctx->codec_id == AV_CODEC_ID_APNG;
    if (animated && s->blend_op == APNG_BLEND_OP_OVER && avctx->pix_fmt != AV_PIX_FMT_RGBA &&
        avctx->pix_fmt != AV_PIX_FMT_YA8) {
        avpriv_request_sample(avctx, "Blending with pixel format %s", av_get_pix_fmt_name(avctx->pix_fmt));
        return AVERROR_PATCHWELCOME;
    }
    ff_progress_frame_await(&s->last_picture, INT_MAX);
    int ret = png_output_view(p, pkt, &current);
    if (ret < 0)
        return ret;
    int width = av_image_get_linesize(p->format, p->width, 0);
    const AVPacket writing = { .data = current.base };
    if ((ret = ff_vive_bind_encoder_plane(last, 0, width, p->height, &writing,
                          current.size, vive_png_decoder_readable)) < 0)
        return ret;
    png_view(last, width, p->height, &previous);
    if (!animated) {
        size_t row = FFMIN(width, s->width * s->bpp);
        return vive_png_registered_delta(previous.base, previous.size, current.base, current.size,
                previous.first, previous.pitch, current.first, current.pitch, row, s->height) ? 0 : AVERROR_INVALIDDATA;
    }
    int bytes = s->color_type == PNG_COLOR_TYPE_PALETTE ? 4 : s->bpp;
    return vive_png_registered_layer(previous.base, previous.size, current.base, current.size, previous.first,
            previous.pitch, current.first, current.pitch, p->width, p->height, s->x_offset, s->y_offset,
            s->cur_w, s->cur_h, bytes, s->blend_op) ? 0 : AVERROR_INVALIDDATA;
}

static int png_checked_clear(PNGDecContext *s, const AVFrame *p, const AVPacket *pkt)
{
    DecodedPNGView v;
    int ret = av_frame_copy(s->picture.f, p);
    if (ret < 0 || (ret = png_output_view(s->picture.f, pkt, &v)) < 0)
        return ret;
    return vive_png_registered_clear_rect(v.base, v.size, v.first, v.pitch,
            s->x_offset, s->y_offset, s->cur_w, s->cur_h,
            s->color_type == PNG_COLOR_TYPE_PALETTE ? 4 : s->bpp) ? 0 : AVERROR_INVALIDDATA;
}

#include <vive_png_raster.inc>
#include <vive_png_metadata.inc>
