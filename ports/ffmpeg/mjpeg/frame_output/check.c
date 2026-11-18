/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/mjpegdec.c"
#include "mjpeg_output_adapter.h"

static int stock_output(MJpegDecodeContext *s, AVFrame *frame)
{
    AVCodecContext *avctx = s->avctx;
    int ret, is16bit, hshift, vshift, index;
#include "stock_output.inc"
    return 0;
}

typedef struct {
    MJpegDecodeContext s;
    AVFrame *frame;
} TestFrame;

static void prepare(TestFrame *test, AVCodecContext *ctx, int fmt, unsigned id)
{
    const int hscale[] = { 0, 1, 2, 4 }, vscale[] = { 0, 1, 2 };
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    MJpegDecodeContext *s = &test->s;
    AVFrame *pic = av_frame_alloc();
    unsigned state = 1 + id;
    s->picture_ptr = pic;
    s->avctx = ctx;
    ctx->pix_fmt = pic->format = fmt;
    pic->width = s->width = 1 + id % 31;
    pic->height = s->height = 1 + id / 7 % 27;
    s->nb_components = av_pix_fmt_count_planes(fmt);
    s->rgb = id % 3 == 0;
    s->flipped = id & 4;
    s->adobe_transform = id % 3;
    s->orig_height = s->height;
    ctx->coded_height = s->height + (id % 5 == 1 ? 7 : 0);
    ctx->lowres = id % 4;
    ctx->height = FFMAX(1, AV_CEIL_RSHIFT(ctx->coded_height, ctx->lowres) - 1);
    ctx->codec_tag = (id & 1) ? MKTAG('A','V','R','n') : MKTAG('m','j','p','g');
    for (int p = 0; p < s->nb_components; p++) {
        int h = p && p < 3 ? AV_CEIL_RSHIFT(s->height, desc->log2_chroma_h) : s->height;
        int pitch = s->width * 2 + 9 + p, field = 1 + ((id >> 5) & 1);
        int flip = (id >> (p + 1)) & 1;
        s->upscale_h[p] = hscale[(id >> (p + 1)) % 4];
        s->upscale_v[p] = vscale[(id / (p + 3)) % 3];
        pic->buf[p] = av_buffer_alloc((size_t)pitch * (h + 1) * field);
        av_assert0(pic->buf[p]);
        for (size_t i = 0; i < pic->buf[p]->size; i++) {
            state = 1664525 * state + 1013904223;
            pic->buf[p]->data[i] = state >> 24;
        }
        pic->linesize[p] = flip ? -pitch : pitch;
        s->linesize[p] = pic->linesize[p] * field;
        pic->data[p] = pic->buf[p]->data + (flip ? (h - 1) * pitch * field : 0);
    }
    test->frame = av_frame_alloc();
    av_assert0(av_frame_ref(test->frame, pic) == 0);
    if (id % 3) {
        s->stereo3d = av_stereo3d_alloc();
        s->stereo3d->type = AV_STEREO3D_SIDEBYSIDE;
        s->stereo3d->flags = id & 1;
    }
    s->iccnum = id % 5;
    s->iccread = id % 7 ? s->iccnum : 0;
    if (s->iccnum)
        s->iccentries = av_calloc(s->iccnum, sizeof(*s->iccentries));
    for (int i = 0; i < s->iccnum; i++) {
        ICCEntry *e = &s->iccentries[i];
        e->length = 1 + (i * 47 + id) % 61;
        e->data = av_malloc(e->length);
        memset(e->data, i * 3 + id, e->length);
    }
    if (id % 4 == 1) {
        uint64_t orientation = 1 + id % 8;
        av_assert0(av_exif_set_entry(ctx, &s->exif_metadata, 0x112, AV_TIFF_SHORT, 1,
                                     NULL, 0, &orientation) >= 0);
    }
    if (id % 5 == 2) {
        AVFrameSideData *side = av_frame_new_side_data(test->frame, AV_FRAME_DATA_ICC_PROFILE, 3);
        memcpy(side->data, "icc", 3);
    }
}

static void compare(const TestFrame *a, const TestFrame *b)
{
    const AVFrame *x = a->frame, *y = b->frame;
    av_assert0(x->height == y->height && x->crop_top == y->crop_top && x->nb_side_data == y->nb_side_data);
    av_assert0(!!a->s.stereo3d == !!b->s.stereo3d && !!a->s.exif_metadata.entries == !!b->s.exif_metadata.entries);
    for (int i = 0; i < x->nb_side_data; i++) {
        AVFrameSideData *s = x->side_data[i], *t = y->side_data[i];
        av_assert0(s->type == t->type && s->size == t->size && !memcmp(s->data, t->data, s->size));
    }
    for (int p = 0; p < a->s.nb_components; p++) {
        const AVBufferRef *s = a->s.picture_ptr->buf[p], *t = b->s.picture_ptr->buf[p];
        av_assert0(s->size == t->size && !memcmp(s->data, t->data, s->size));
        av_assert0(x->linesize[p] == y->linesize[p]);
        for (int k = 0; k < a->s.nb_components; k++) {
            const AVBufferRef *base = x->buf[k];
            uintptr_t offset = (uintptr_t)x->data[p] - (uintptr_t)base->data;
            if (offset < base->size)
                av_assert0(y->data[p] == y->buf[k]->data + offset);
        }
    }
}

static void free_frame(TestFrame *t)
{
    av_freep(&t->s.stereo3d);
    reset_icc_profile(&t->s);
    av_exif_free(&t->s.exif_metadata);
    av_frame_free(&t->frame);
    av_frame_free(&t->s.picture_ptr);
}

int main(void)
{
    const enum AVPixelFormat formats[] = { AV_PIX_FMT_GBRAP, AV_PIX_FMT_YUVA444P, AV_PIX_FMT_GBRP,
        AV_PIX_FMT_YUVJ440P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVA420P16 };
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    AVCodecContext *ctx[2];
    int refused = 0, icc = 0, flips = 0;
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 2; i++) {
        ctx[i] = avcodec_alloc_context3(codec);
        ctx[i]->thread_count = 1;
        if (i) {
            ctx[i]->side_data_prefer_packet = av_malloc(sizeof(int));
            ctx[i]->side_data_prefer_packet[0] = -1;
            ctx[i]->nb_side_data_prefer_packet = 1;
        }
        av_assert0(avcodec_open2(ctx[i], codec, NULL) == 0);
    }
    for (unsigned id = 0; id < 4096; id++) {
        TestFrame a = {0}, b = {0};
        int fmt = formats[id % FF_ARRAY_ELEMS(formats)];
        prepare(&a, ctx[id % 2], fmt, id);
        prepare(&b, ctx[id % 2], fmt, id);
        if (id % 13 == 4) av_max_alloc(23);
        int left = stock_output(&a.s, a.frame);
        int right = mjpeg_present_frame(&b.s, b.frame);
        av_max_alloc(SIZE_MAX);
        av_assert0(left == right);
        compare(&a, &b);
        refused += left < 0;
        icc += !!av_frame_get_side_data(a.frame, AV_FRAME_DATA_ICC_PROFILE);
        flips += a.s.flipped && !a.s.rgb;
        free_frame(&a);
        free_frame(&b);
    }
    for (int i = 0; i < 2; i++) avcodec_free_context(&ctx[i]);
    av_assert0(refused && icc && flips);
    printf("4096 frame presentations, %d allocation refusals, %d ICC frames, %d flips\n", refused, icc, flips);
    return 0;
}
