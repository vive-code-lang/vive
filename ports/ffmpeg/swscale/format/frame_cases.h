/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/hdr_dynamic_metadata.h"
#include "libavutil/hwcontext.h"
#include "libavutil/mastering_display_metadata.h"

static void color_facts(const SwsColor *c)
{
    printf(" %d %d", c->prim, c->trc);
    ratio(c->min_luma); ratio(c->max_luma); ratio(c->frame_avg); ratio(c->frame_peak);
    ratio(c->gamut.r.x); ratio(c->gamut.r.y); ratio(c->gamut.g.x); ratio(c->gamut.g.y);
    ratio(c->gamut.b.x); ratio(c->gamut.b.y);
}

static AVFrame *tagged_frame(int format, int profile)
{
    AVFrame *f = av_frame_alloc();
    f->format = format; f->width = 35; f->height = 21;
    f->colorspace = profile & 1 ? AVCOL_SPC_BT709 : AVCOL_SPC_UNSPECIFIED;
    f->color_range = profile % 3;
    f->color_primaries = profile & 1 ? AVCOL_PRI_BT2020 : AVCOL_PRI_UNSPECIFIED;
    const int trc[] = {AVCOL_TRC_UNSPECIFIED, AVCOL_TRC_BT709, AVCOL_TRC_SMPTEST2084, AVCOL_TRC_ARIB_STD_B67};
    f->color_trc = trc[profile & 3];
    f->chroma_location = AVCHROMA_LOC_CENTER;
    if (profile & 1) f->flags |= AV_FRAME_FLAG_INTERLACED;
    if (profile == 11) {
        f->format = AV_PIX_FMT_VULKAN;
        f->hw_frames_ctx = av_buffer_allocz(sizeof(AVHWFramesContext));
        ((AVHWFramesContext *)f->hw_frames_ctx->data)->sw_format = format;
    }
    AVMasteringDisplayMetadata *m = av_mastering_display_metadata_create_side_data(f);
    m->has_luminance = profile % 3 != 0;
    m->has_primaries = profile % 3 != 1;
    m->min_luminance = av_make_q(1, 25);
    m->max_luminance = av_make_q(700, 1);
    for (int j = 0; j < 3; j++)
        for (int k = 0; k < 2; k++)
            m->display_primaries[j][k] = av_make_q(50 + 9 * j + k, 117);
    AVDynamicHDRPlus *hdr = av_dynamic_hdr_plus_create_side_data(f);
    hdr->num_windows = profile != 1;
    hdr->application_version = profile == 4 ? 2 : profile & 1;
    AVHDRPlusColorTransformParams *t = &hdr->params[0];
    if (profile & 2) {
        t->maxscl[0] = av_make_q(1, 8);
        t->maxscl[1] = av_make_q(1, 2);
        t->maxscl[2] = av_make_q(3, 8);
    } else {
        for (int i = 0; i < 3; i++) t->maxscl[i] = av_make_q(0, 1);
    }
    t->average_maxrgb = av_make_q(11, 73);
    t->num_distribution_maxrgb_percentiles = profile % 5;
    for (int i = 0; i < t->num_distribution_maxrgb_percentiles; i++)
        t->distribution_maxrgb[i].percentile = av_make_q(20 - abs(i - 2), 23);
    return f;
}

static void frame_cases(void)
{
    for (int i = -2; i <= AV_PIX_FMT_NB + 1; i++) {
        printf("capability %d => %d %d %d %d", i,
               sws_isSupportedInput(i), sws_isSupportedOutput(i), sws_isSupportedEndiannessConversion(i),
               sws_test_hw_format(i));
        for (int out = 0; out < 2; out++)
            printf(" %d %d %d %d", sws_test_format(i, out), sws_test_colorspace(i, out),
                   sws_test_primaries(i, out), sws_test_transfer(i, out));
        putchar('\n');
    }
    const int formats[] = {AV_PIX_FMT_YUV420P, AV_PIX_FMT_RGB24, AV_PIX_FMT_YUVJ422P,
                           AV_PIX_FMT_GRAYF32LE, AV_PIX_FMT_BAYER_BGGR8, AV_PIX_FMT_XYZ12BE};
    for (unsigned i = 0; i < sizeof(formats)/sizeof(formats[0]); i++) {
        for (int p = 0; p < 12; p++) {
            AVFrame *a = tagged_frame(formats[i], p), *b = tagged_frame(formats[i], (p + 3) % 12);
            printf("frames %d %d => %d %d %d", formats[i], p, sws_test_frame(a, 0),
                   sws_test_frame(a, 1), sws_is_noop(a, b));
            for (int k = 0; k < 2; k++) {
                SwsFormat x = ff_fmt_from_frame(a, k);
                SwsFormat y = ff_fmt_from_frame(b, k);
                printf(" |%d %d %d %d %d %d %d %d", x.width, x.height, x.interlaced, x.format,
                       x.hw_format, x.csp, x.range, x.loc);
                color_facts(&x.color);
                printf(" |%d", ff_infer_colors(&x.color, &y.color));
                color_facts(&x.color); color_facts(&y.color);
            }
            putchar('\n');
            av_frame_free(&a); av_frame_free(&b);
        }
    }
    for (int variant = 0; variant < 5; variant++) {
        AVFrame *a = tagged_frame(AV_PIX_FMT_YUV420P, 3), *b = tagged_frame(AV_PIX_FMT_YUV420P, 3);
        if (variant == 1) b->height++;
        if (variant == 2) b->color_range = AVCOL_RANGE_MPEG;
        if (variant == 3) {
            AVDynamicHDRPlus *dyn = (AVDynamicHDRPlus *)av_frame_get_side_data(b, AV_FRAME_DATA_DYNAMIC_HDR_PLUS)->data;
            dyn->params[0].maxscl[0] = av_make_q(1, 5);
        }
        if (variant == 4) {
            AVMasteringDisplayMetadata *m = (AVMasteringDisplayMetadata *)av_frame_get_side_data(b, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA)->data;
            m->display_primaries[0][0].num *= 2;
            m->display_primaries[0][0].den *= 2;
        }
        printf("noop %d => %d\n", variant, sws_is_noop(a, b));
        av_frame_free(&a); av_frame_free(&b);
    }
}
