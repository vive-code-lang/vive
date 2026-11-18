/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/hwcontext.h"
#include "libavutil/hwcontext_vulkan.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int roundtrip(AVBufferRef *frames, enum AVPixelFormat format, int width, int height, int pass)
{
    AVFrame *input = av_frame_alloc(), *image = av_frame_alloc(), *output = av_frame_alloc();
    int bytes = av_image_get_buffer_size(format, width, height, 1);
    uint8_t *copy = av_malloc(bytes);
    int ret = AVERROR(ENOMEM);
    if (!input || !image || !output || !copy) goto end;
    input->format = format;
    input->width = width;
    input->height = height;
    input->buf[0] = av_buffer_alloc(bytes);
    if (!input->buf[0]) goto end;
    ret = av_image_fill_arrays(input->data, input->linesize, input->buf[0]->data, format, width, height, 1);
    if (ret < 0) goto end;
    for (int i = 0; i < bytes; i++)
        input->buf[0]->data[i] = i * 19 + pass * 71;
    ret = av_hwframe_get_buffer(frames, image, 0);
    if (ret < 0) goto end;
    ret = av_hwframe_transfer_data(image, input, 0);
    if (ret < 0) goto end;
    ret = av_hwframe_transfer_data(output, image, 0);
    if (ret < 0) goto end;
    ret = av_image_copy_to_buffer(copy, bytes, (const uint8_t * const *)output->data, output->linesize, format, width, height, 1);
    if (ret == bytes && !memcmp(input->buf[0]->data, copy, bytes))
        ret = bytes;
    else
        ret = AVERROR_INVALIDDATA;
end:
    av_free(copy);
    av_frame_free(&input);
    av_frame_free(&image);
    av_frame_free(&output);
    return ret;
}

int main(void)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_RGBA, AV_PIX_FMT_NV12,
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_P010LE, AV_PIX_FMT_YUV444P,
    };
    AVBufferRef *device = NULL;
    int admitted = 0, rejected = 0, status = 0;
    if (av_hwdevice_ctx_create(&device, AV_HWDEVICE_TYPE_VULKAN, NULL, NULL, 0) < 0) return 1;
    for (unsigned i = 0; i < sizeof(formats) / sizeof(formats[0]); i++) {
        for (int mode = 0; mode < 4; mode++) {
            AVBufferRef *frames = av_hwframe_ctx_alloc(device);
            if (!frames) return 2;
            AVHWFramesContext *fc = (AVHWFramesContext *)frames->data;
            AVVulkanFramesContext *vk = fc->hwctx;
            fc->format = AV_PIX_FMT_VULKAN; fc->sw_format = formats[i];
            fc->width = 36; fc->height = 26;
            vk->tiling = (mode & 1) ? VK_IMAGE_TILING_LINEAR : VK_IMAGE_TILING_OPTIMAL;
            if (mode & 2) vk->flags |= AV_VK_FRAME_FLAG_DISABLE_MULTIPLANE;
            int ret = av_hwframe_ctx_init(frames);
            printf("%-10s mode=%d init=%d", av_get_pix_fmt_name(formats[i]), mode, ret);
            if (ret == 0) {
                int first = roundtrip(frames, formats[i], 36, 26, 0);
                int second = roundtrip(frames, formats[i], 36, 26, 1);
                printf(" flags=%x usage=%x layers=%d bytes=%d,%d", vk->img_flags, vk->usage, vk->nb_layers, first, second);
                if (first < 0 || second < 0) status = 3;
                admitted++;
            } else {
                rejected++;
            }
            puts("");
            av_buffer_unref(&frames);
        }
    }
    av_buffer_unref(&device);
    printf("admitted=%d rejected=%d\n", admitted, rejected);
    return status ? status : !admitted;
}
