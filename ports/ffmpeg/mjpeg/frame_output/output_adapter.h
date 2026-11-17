/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_output.h"

typedef struct {
    MJpegDecodeContext *s;
    AVFrame *frame;
    AVFrameSideData *icc;
} ViveJpegOutput;

static inline ViveJpegOutput *jpeg_output(uint64_t job)
{
    return (ViveJpegOutput *)(uintptr_t)job;
}

bool ff_vive_out_chroma(uint64_t job, uint64_t *code, uint64_t *hs, uint64_t *vs)
{
    int h = 0, v = 0;
    *code = av_pix_fmt_get_chroma_sub_sample(jpeg_output(job)->s->avctx->pix_fmt, &h, &v);
    *hs = h;
    *vs = v;
    return true;
}

bool ff_vive_out_hrow(uint64_t job, uint64_t p, uint64_t y, uint64_t width,
                      uint64_t scale, uint64_t wide)
{
    MJpegDecodeContext *s = jpeg_output(job)->s;
    uint8_t *row = s->picture_ptr->data[p] + (ptrdiff_t)y * s->linesize[p];
    return vive_mjpeg_output_horizontal(row, width << wide, width, scale, wide, HAVE_BIGENDIAN);
}

bool ff_vive_out_vplane(uint64_t job, uint64_t p, uint64_t width, uint64_t height, uint64_t scale)
{
    MJpegDecodeContext *s = jpeg_output(job)->s;
    ptrdiff_t step = s->linesize[p];
    uint8_t *base = s->picture_ptr->data[p];
    size_t pitch = step < 0 ? -step : step;
    if (step < 0)
        base += ((ptrdiff_t)height - 1) * step;
    return vive_mjpeg_output_vertical(base, (height - 1) * pitch + width,
                                      width, height, pitch, step < 0, scale);
}

bool ff_vive_out_flip(uint64_t job, uint64_t p, uint64_t h)
{
    AVFrame *f = jpeg_output(job)->frame;
    if (f->data[p]) {
        f->data[p] += ((ptrdiff_t)h - 1) * f->linesize[p];
        f->linesize[p] = -f->linesize[p];
    }
    return true;
}

bool ff_vive_out_swap(uint64_t job, uint64_t a, uint64_t b)
{
    AVFrame *f = jpeg_output(job)->frame;
    FFSWAP(uint8_t *, f->data[a], f->data[b]);
    FFSWAP(int, f->linesize[a], f->linesize[b]);
    return true;
}

bool ff_vive_out_inks(uint64_t job, uint64_t y, uint64_t width, uint64_t ycck)
{
    AVFrame *f = jpeg_output(job)->s->picture_ptr;
    uint8_t *row[4];
    for (int p = 0; p < 4; p++)
        row[p] = f->data[p] + (ptrdiff_t)y * f->linesize[p];
    return vive_mjpeg_output_color_row(row[0], width, row[1], width, row[2], width,
                                       row[3], width, width, ycck);
}

bool ff_vive_out_stereo(uint64_t job)
{
    ViveJpegOutput *out = jpeg_output(job);
    AVStereo3D *to = av_stereo3d_create_side_data(out->frame);
    if (to) {
        to->type = out->s->stereo3d->type;
        to->flags = out->s->stereo3d->flags;
    }
    av_freep(&out->s->stereo3d);
    return true;
}

bool ff_vive_out_icc_size(uint64_t job, uint64_t i, uint64_t *size)
{
    *size = jpeg_output(job)->s->iccentries[i].length;
    return true;
}

bool ff_vive_out_icc_alloc(uint64_t job, uint64_t size, uint64_t *code, uint64_t *allocated)
{
    ViveJpegOutput *out = jpeg_output(job);
    int ret = ff_frame_new_side_data(out->s->avctx, out->frame, AV_FRAME_DATA_ICC_PROFILE,
                                     size, &out->icc);
    if (ret < 0)
        av_log(out->s->avctx, AV_LOG_ERROR, "Could not allocate frame side data\n");
    *code = ret;
    *allocated = out->icc != NULL;
    return true;
}

bool ff_vive_out_icc_copy(uint64_t job, uint64_t i, uint64_t offset)
{
    ViveJpegOutput *out = jpeg_output(job);
    memcpy(out->icc->data + offset, out->s->iccentries[i].data, out->s->iccentries[i].length);
    return true;
}

bool ff_vive_out_exif(uint64_t job)
{
    ViveJpegOutput *out = jpeg_output(job);
    int ret = ff_decode_exif_attach_ifd(out->s->avctx, out->frame, &out->s->exif_metadata);
    av_exif_free(&out->s->exif_metadata);
    if (ret < 0)
        av_log(out->s->avctx, AV_LOG_WARNING, "couldn't attach EXIF metadata\n");
    return true;
}

bool ff_vive_out_crop(uint64_t job, uint64_t h, uint64_t top)
{
    AVFrame *f = jpeg_output(job)->frame;
    f->height = h;
    f->crop_top = top;
    return true;
}

static int mjpeg_present_frame(MJpegDecodeContext *s, AVFrame *frame)
{
    AVCodecContext *ctx = s->avctx;
    enum AVPixelFormat fmt = ctx->pix_fmt;
    ViveJpegOutput out = { .s = s, .frame = frame };
    uint64_t result;
    bool crop_tag = ctx->codec_id != AV_CODEC_ID_SMVJPEG &&
                    (ctx->codec_tag == MKTAG('A','V','R','n') || ctx->codec_tag == MKTAG('A','V','D','J'));
    unsigned format = fmt == AV_PIX_FMT_GBRP ? 1 : fmt == AV_PIX_FMT_GBRAP ? 2 :
                      fmt == AV_PIX_FMT_YUVA444P ? 3 : 0;
    bool ok = vive_mjpeg_output_frame((uintptr_t)&out, s->width, s->height,
              s->picture_ptr->width, s->picture_ptr->height, frame->height, s->nb_components,
              av_pix_fmt_desc_get(fmt)->comp[0].step > 1, AV_RL32(s->upscale_h), AV_RL32(s->upscale_v),
              s->flipped, s->rgb, format, s->adobe_transform, !!s->stereo3d, s->iccnum, s->iccread,
              !!s->exif_metadata.entries, crop_tag, ctx->coded_height, s->orig_height, ctx->height,
              ctx->lowres, &result);
    return ok ? (int)result : AVERROR_INVALIDDATA;
}
