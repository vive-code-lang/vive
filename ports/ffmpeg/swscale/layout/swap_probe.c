/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/buffer.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

static void keep_storage(void *opaque, uint8_t *data) { (void)opaque; (void)data; }

static AVFrame *view(uint8_t *base, int stride, int active, int extra, int w, int h,
                     enum AVPixelFormat fmt)
{
    AVFrame *f = av_frame_alloc();
    if (!f) exit(2);
    int advance = (h - 1) * abs(stride);
    f->buf[0] = av_buffer_create(base, advance + active + extra, keep_storage, NULL, 0);
    if (!f->buf[0]) exit(2);
    f->format = fmt; f->width = w; f->height = h;
    f->linesize[0] = stride;
    f->data[0] = base + (stride < 0 ? advance : 0);
    for (int p = 1; p < av_pix_fmt_count_planes(fmt); p++) {
        f->buf[p] = av_buffer_allocz(advance + abs(stride) + 64);
        if (!f->buf[p]) exit(2);
        f->buf[p]->size = advance + active + extra;
        f->data[p] = f->buf[p]->data + (stride < 0 ? advance : 0);
        f->linesize[p] = stride;
    }
    return f;
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    av_log_set_level(AV_LOG_ERROR);
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    struct Context {
        SwsContext *ctx;
        enum AVPixelFormat src, dst;
        int width, height;
    } previous[3] = {0};
    char source[64], target[64];
    int w, h, bytes, sp, dp, offset, api, sr, dr;
    while (scanf("%63s %63s%d%d%d%d%d%d%d%d%d", source, target, &w, &h, &bytes, &sp,
                 &dp, &offset, &api, &sr, &dr) == 11) {
        uint8_t memory[4096];
        for (int i = 0; i < sizeof(memory); i++) memory[i] = 17 * i + 111 * (i >> 3) + 9;
        enum AVPixelFormat sf = av_get_pix_fmt(source), df = av_get_pix_fmt(target);
        int active = av_image_get_linesize(sf, w, 0);
        if (sf < 0 || df < 0 || active < 0) { fprintf(stderr, "unknown format %s -> %s\n", source, target); return 3; }
        AVFrame *in = view(memory + 64, sp, active, sr, w, h, sf);
        AVFrame *out = view(memory + 64 + offset, dp, active, dr, w, h, df);
        struct Context *entry = &previous[api];
        if (!entry->ctx || entry->src != sf || entry->dst != df || entry->width != w || entry->height != h) {
            sws_freeContext(entry->ctx);
            *entry = (struct Context){sws_alloc_context(), sf, df, w, h};
            if (!entry->ctx) return 3;
            entry->ctx->flags = SWS_POINT;
            entry->ctx->threads = 1;
            if (api != 2) {
                entry->ctx->src_format = sf; entry->ctx->dst_format = df;
                entry->ctx->src_w = entry->ctx->dst_w = w;
                entry->ctx->src_h = entry->ctx->dst_h = h;
                if (sws_init_context(entry->ctx, NULL, NULL) < 0) return 3;
            }
        }
        SwsContext *c = entry->ctx;
        int status = api ? sws_scale_frame(c, out, in)
                         : sws_scale(c, (const uint8_t *const *)in->data, in->linesize, 0, h,
                                     out->data, out->linesize);
        if (status < 0) return 4;
        fwrite(memory, 1, sizeof(memory), stdout);
        av_frame_free(&in);
        av_frame_free(&out);
    }
    for (int i = 0; i < 3; i++) sws_freeContext(previous[i].ctx);
    return 0;
}
