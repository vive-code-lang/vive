/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/hwcontext.h"
#include "libswscale/swscale.h"

static AVFrame *frame(enum AVPixelFormat fmt)
{
    AVFrame *f = av_frame_alloc();
    if (!f) abort();
    f->width = 19; f->height = 13; f->format = fmt;
    return f;
}

static void hardware(AVFrame *f, AVBufferRef *device, int backed)
{
    f->hw_frames_ctx = av_buffer_allocz(sizeof(AVHWFramesContext));
    if (!f->hw_frames_ctx) abort();
    ((AVHWFramesContext *)f->hw_frames_ctx->data)->device_ref = device;
    if (backed) f->data[0] = (uint8_t *)f;
}

int main(void)
{
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    for (int mode = 0; mode < 17; mode++) {
        AVFrame *src = frame(AV_PIX_FMT_YUV420P), *dst = frame(AV_PIX_FMT_RGB24);
        AVBufferRef *devices[2] = {0};
        ctx->threads = 1; ctx->dither = SWS_DITHER_AUTO;
        ctx->alpha_blend = SWS_ALPHA_BLEND_NONE; ctx->flags = SWS_BICUBIC;
        switch (mode) {
        case 1: ctx->threads = -1; break;
        case 2: ctx->threads = 1000000; break;
        case 3: ctx->dither = -1; break;
        case 4: ctx->dither = SWS_DITHER_NB; break;
        case 5: ctx->alpha_blend = -1; break;
        case 6: ctx->alpha_blend = SWS_ALPHA_BLEND_NB; break;
        case 7: src->flags |= AV_FRAME_FLAG_INTERLACED; break;
        case 8: dst->flags |= AV_FRAME_FLAG_INTERLACED; break;
        case 9: ctx->flags |= SWS_STRICT; break;
        case 10: dst->format = AV_PIX_FMT_RGB4; break;
        case 11: src->format = AV_PIX_FMT_RGB4; break;
        case 12: case 13: case 14: case 15: case 16:
            devices[0] = av_buffer_allocz(sizeof(AVHWDeviceContext));
            devices[1] = av_buffer_allocz(sizeof(AVHWDeviceContext));
            if (!devices[0] || !devices[1]) abort();
            ((AVHWDeviceContext *)devices[0]->data)->type = AV_HWDEVICE_TYPE_CUDA;
            ((AVHWDeviceContext *)devices[1]->data)->type = AV_HWDEVICE_TYPE_CUDA;
            if (mode != 13) hardware(src, devices[0], mode != 14);
            if (mode != 12) hardware(dst, mode == 15 ? devices[1] : devices[0], mode != 14);
            break;
        }
        int rc = sws_frame_setup(ctx, dst, src);
        int observations[] = {rc, sws_frame_setup(ctx, NULL, src), sws_frame_setup(ctx, dst, NULL),
                              sws_scale_frame(ctx, NULL, src), sws_scale_frame(ctx, dst, NULL)};
        if (mode == 0 && rc != 0) abort();
        if (mode >= 12 && rc >= 0) abort();
        int header[] = {1300, 0, 0, mode, 0, sizeof(observations)};
        fwrite(header, sizeof(header), 1, stdout); fwrite(observations, sizeof(observations), 1, stdout);
        av_frame_free(&dst); av_frame_free(&src);
        av_buffer_unref(&devices[0]); av_buffer_unref(&devices[1]);
    }
    sws_free_context(&ctx);
    fprintf(stderr, "85 public admission outcomes\n");
    return 0;
}
