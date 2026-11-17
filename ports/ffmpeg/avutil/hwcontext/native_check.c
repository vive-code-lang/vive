/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/hwcontext.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static void number(int value) { fwrite(&value, sizeof(value), 1, stdout); }
static void success(int rc) { number(rc); if (rc < 0) exit(1); }
static void capture(const AVFrame *f, unsigned seed)
{
    if (f->format != AV_PIX_FMT_NV12) exit(1);
    for (unsigned p = 0; p < 2; p++) {
        for (unsigned y = 0; y < (unsigned)(p ? f->height / 2 : f->height); y++) {
            const uint8_t *row = f->data[p] + y * f->linesize[p];
            for (unsigned x = 0; x < (unsigned)f->width; x++)
                if (row[x] != (uint8_t)(seed + x * 29 + y * 17 + p * 113)) exit(1);
            fwrite(row, 1, f->width, stdout);
        }
    }
}

int main(int argc, char **argv)
{
#if defined(__APPLE__)
    const char *platform = "videotoolbox";
#else
    const char *platform = "vulkan";
#endif
    const char *name = argc > 1 ? argv[1] : platform;
    enum AVHWDeviceType type = av_hwdevice_find_type_by_name(name);
    AVBufferRef *device = NULL, *same = NULL;
    success(av_hwdevice_ctx_create(&device, type, NULL, NULL, 0));
    success(av_hwdevice_ctx_create_derived(&same, type, device, 0));
    if (device->data != same->data) return 1;
    av_buffer_unref(&same);
    AVHWFramesConstraints *limits = av_hwdevice_get_hwframe_constraints(device, NULL);
    if (!limits || !limits->valid_hw_formats) return 1;
    enum AVPixelFormat hwfmt = limits->valid_hw_formats[0];
    av_hwframe_constraints_free(&limits);
    for (int round = 0; round < 2; round++) {
        AVBufferRef *frames = av_hwframe_ctx_alloc(device), *derived = NULL, *back = NULL;
        AVHWFramesContext *ctx = frames ? (AVHWFramesContext *)frames->data : NULL;
        if (!ctx) return 1;
        ctx->format = hwfmt; ctx->sw_format = AV_PIX_FMT_NV12;
        ctx->width = 64 + round * 6; ctx->height = 32 + round * 2;
        ctx->initial_pool_size = round * 3;
        success(av_hwframe_ctx_init(frames));
        for (int dir = 0; dir < 2; dir++) {
            enum AVPixelFormat *formats = NULL;
            success(av_hwframe_transfer_get_formats(frames, dir, &formats, 0));
            for (unsigned i = 0; formats[i] != AV_PIX_FMT_NONE; i++) number(formats[i]);
            number(AV_PIX_FMT_NONE);
            av_free(formats);
        }
        AVFrame *sw = av_frame_alloc(), *hw = av_frame_alloc(), *out = av_frame_alloc(), *map = av_frame_alloc();
        if (!sw || !hw || !out || !map) return 1;
        sw->width = ctx->width; sw->height = ctx->height; sw->format = AV_PIX_FMT_NV12;
        success(av_frame_get_buffer(sw, 32));
        for (int p = 0; p < 2; p++)
            for (int y = 0; y < (p ? sw->height / 2 : sw->height); y++)
                for (int x = 0; x < sw->width; x++)
                    sw->data[p][y * sw->linesize[p] + x] = round + x * 29 + y * 17 + p * 113;
        success(av_hwframe_get_buffer(frames, hw, 0));
        success(av_hwframe_transfer_data(hw, sw, 0));
        if (round) out->format = AV_PIX_FMT_NV12;
        success(av_hwframe_transfer_data(out, hw, 0)); capture(out, round);
        int mapped = av_hwframe_map(map, hw, AV_HWFRAME_MAP_READ);
        number(mapped);
        if (mapped >= 0) capture(map, round);
        success(av_hwframe_ctx_create_derived(&derived, hwfmt, device, frames, AV_HWFRAME_MAP_READ));
        success(av_hwframe_ctx_init(derived));
        success(av_hwframe_ctx_create_derived(&back, hwfmt, device, derived, 0));
        if (back->data != frames->data) return 1;
        av_buffer_unref(&back); av_buffer_unref(&derived);
        av_frame_free(&map); av_frame_free(&out); av_frame_free(&hw); av_frame_free(&sw);
        av_buffer_unref(&frames);
    }
    av_buffer_unref(&device);
    return ferror(stdout);
}
