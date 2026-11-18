/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#undef avcodec_default_get_buffer2
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include <stdlib.h>

/* The packet probe calls this in place of its ordinary FFmpeg allocator. */
int prores_test_buffer(AVCodecContext *codec, AVFrame *frame, int flags)
{
    int ret = avcodec_default_get_buffer2(codec, frame, flags);
    const char *setting = getenv("VIVE_PRORES_TEST_LAYOUT");
    if (ret < 0 || !setting)
        return ret;
    int layout = atoi(setting);
    int planes = av_pix_fmt_count_planes(frame->format);
    if (layout & 2) {
        int width = frame->width, height = frame->height;
        int align[AV_NUM_DATA_POINTERS];
        avcodec_align_dimensions2(codec, &width, &height, align);
        for (int i = 0; i < AV_NUM_DATA_POINTERS; i++) {
            av_buffer_unref(&frame->buf[i]);
            frame->data[i] = NULL;
            frame->linesize[i] = 0;
        }
        for (int i = 0; i < planes; i++) {
            int stride = FFALIGN(av_image_get_linesize(frame->format, width, i), 64) + i * 64;
            frame->buf[i] = av_buffer_alloc((size_t)height * stride + AV_INPUT_BUFFER_PADDING_SIZE);
            if (!frame->buf[i])
                return AVERROR(ENOMEM);
            frame->data[i] = frame->buf[i]->data;
            frame->linesize[i] = stride;
        }
    }
    if (layout & 1) {
        int last_row = FFALIGN(frame->height, 32) - 1;
        for (int i = 0; i < planes; i++) {
            frame->data[i] += (ptrdiff_t)last_row * frame->linesize[i];
            frame->linesize[i] = -frame->linesize[i];
        }
    }
    return 0;
}
