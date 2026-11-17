/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale_internal.h"

/* Present the same source upside down and mirror the full-size destination.
 * This controls the row phase of the native filter for a bottom-up stream. */
static void mirror(AVFrame *frame)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(frame->format);
    for (int p = 0; p < av_pix_fmt_count_planes(frame->format); p++) {
        int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
        int last = AV_CEIL_RSHIFT(frame->height, sub) - 1;
        frame->data[p] += (ptrdiff_t)last * frame->linesize[p];
        frame->linesize[p] = -frame->linesize[p];
    }
}

static int check_admission(int cpu)
{
    if (!cpu) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    const int w = 16, h = 12;
    SwsContext *s = sws_getContext(w, h, AV_PIX_FMT_YUV420P, w, h, AV_PIX_FMT_YUV420P,
                                   SWS_POINT, NULL, NULL, NULL);
    SwsContext *dynamic = sws_alloc_context();
    AVFrame *src = sws_test_picture(AV_PIX_FMT_YUV420P, w, h, 0, 0);
    AVFrame *dst = sws_test_picture(AV_PIX_FMT_YUV420P, w, h, 5, 1);
    const uint8_t *const *in = (const uint8_t *const *)src->data;
    const uint8_t *missing[4] = {in[0], NULL, in[2], NULL};
    int no_pitch[4] = {src->linesize[0], src->linesize[1], 0, 0};
    int results[] = {
        sws_scale(s, NULL, src->linesize, 0, h, dst->data, dst->linesize),
        sws_scale(s, in, NULL, 0, h, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 0, h, NULL, dst->linesize),
        sws_scale(s, in, src->linesize, 0, h, dst->data, NULL),
        sws_scale(s, missing, src->linesize, 0, h, dst->data, dst->linesize),
        sws_scale(s, in, no_pitch, 0, h, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, -2, 2, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 0, -2, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 0, 14, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 1, 2, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 0, 3, dst->data, dst->linesize),
        sws_scale(s, in, src->linesize, 4, 4, dst->data, dst->linesize),
        sws_scale(dynamic, in, src->linesize, 0, h, dst->data, dst->linesize),
    };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(results); i++)
        if (results[i] != AVERROR(EINVAL)) return 4;
    if (sws_scale(s, in, src->linesize, h, 0, dst->data, dst->linesize) != 0) return 5;
    if (sws_scale(s, in, src->linesize, 0, h, dst->data, dst->linesize) != h) return 6;
    printf("%zu\n", FF_ARRAY_ELEMS(results));
    av_frame_free(&src); av_frame_free(&dst); sws_freeContext(s); sws_freeContext(dynamic);
    return 0;
}

static int scratch_padding(int cpu)
{
    if (!cpu) av_force_cpu_flags(0);
    for (int reverse = 0; reverse < 4; reverse++) {
        AVFrame *src = sws_test_picture(AV_PIX_FMT_RGB0, 8, 8, reverse & 1, 0);
        AVFrame *dst = sws_test_picture(AV_PIX_FMT_RGBA, 8, 8, reverse >> 1, 1);
        AVFrame *expected = sws_test_picture(AV_PIX_FMT_RGBA, 8, 8, reverse >> 1, 1);
        SwsContext *c = sws_getContext(8, 8, AV_PIX_FMT_RGB0, 8, 8, AV_PIX_FMT_RGBA,
                                       SWS_BILINEAR, NULL, NULL, NULL);
        for (int y = 0; y < 8; y++) {
            for (int x = 0; x < 8; x++) {
                uint8_t *p = expected->data[0] + y * expected->linesize[0] + x * 4;
                memcpy(p, src->data[0] + y * src->linesize[0] + x * 4, 3);
                p[3] = 255;
            }
        }
        for (int y = 0; y < 8; y += 4) {
            const uint8_t *planes[4] = {src->data[0] + y * src->linesize[0]};
            if (sws_scale(c, planes, src->linesize, y, 4, dst->data, dst->linesize) != 4) return 7;
        }
        if (memcmp(dst->buf[0]->data, expected->buf[0]->data, dst->buf[0]->size)) return 8;
        av_frame_free(&src); av_frame_free(&dst); av_frame_free(&expected); sws_freeContext(c);
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 3 && !strcmp(argv[2], "padding")) return scratch_padding(atoi(argv[1]));
    if (argc == 3 && !strcmp(argv[2], "admission")) return check_admission(atoi(argv[1]));
    if (argc != 12 && argc != 13) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    enum AVPixelFormat sf = av_get_pix_fmt(argv[2]), df = av_get_pix_fmt(argv[3]);
    int sw = atoi(argv[4]), sh = atoi(argv[5]), dw = atoi(argv[6]), dh = atoi(argv[7]);
    int flip = atoi(argv[8]), step = atoi(argv[9]), gamma = atoi(argv[10]), flags = atoi(argv[11]);
    SwsContext *s = sws_alloc_context();
    if (!s) abort();
    s->src_format = sf; s->dst_format = df;
    s->src_w = sw; s->src_h = sh; s->dst_w = dw; s->dst_h = dh;
    s->gamma_flag = gamma;
    s->flags = flags;
    s->threads = 1;
    if (sws_init_context(s, NULL, NULL) < 0) return 3;
    SwsInternal *c = sws_internal(s);
    int trait[5] = { c->cascaded_context[2] ? 3 : c->cascaded_context[0] ? 2 : 0,
                     c->srcXYZ, c->dstXYZ, c->src0Alpha, c->dst0Alpha };
    fwrite(trait, sizeof(trait), 1, stdout);
    AVFrame *src = sws_test_picture(sf, sw, sh, flip, 0);
    AVFrame *dst = sws_test_picture(df, dw, dh, flip ^ 5, 1);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(sf);
    if (sf == AV_PIX_FMT_PAL8) {
        src->buf[1] = av_buffer_alloc(AVPALETTE_SIZE);
        if (!src->buf[1]) abort();
        src->data[1] = src->buf[1]->data;
        for (int i = 0; i < AVPALETTE_SIZE; i++) src->data[1][i] = i * 73 ^ i >> 4;
    }
    if (argc == 13) { mirror(src); mirror(dst); }
    if (sws_frame_start(s, dst, src) < 0) return 3;
    int result[2] = {0, 0};
    int chunk = FFABS(step), slices = (sh + chunk - 1) / chunk;
    for (int i = 0; i < slices; i++) {
        int y = (step > 0 ? i : slices - i - 1) * chunk;
        int n = FFMIN(chunk, sh - y);
        const uint8_t *plane[4] = { NULL };
        for (int p = 0; p < 4; p++) {
            int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
            if (src->data[p])
                plane[p] = src->data[p] + (ptrdiff_t)(y >> sub) * src->linesize[p];
        }
        int res = sws_scale(s, plane, src->linesize, y, n, dst->data, dst->linesize);
        if (res < 0 && !result[1]) result[1] = res;
        if (res >= 0) result[0] += res;
    }
    sws_frame_end(s);
    if (argc == 13) { mirror(src); mirror(dst); }
    sws_test_write_frame(dst, result);
    av_frame_free(&src); av_frame_free(&dst); sws_freeContext(s);
    return 0;
}
