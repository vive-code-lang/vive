/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    char label[64];
    int reverse, width, backed;
    while (scanf("%63s%d%d%d", label, &reverse, &width, &backed) == 4) {
        enum AVPixelFormat fmt = av_get_pix_fmt(label);
        AVFrame *src = sws_test_picture(AV_PIX_FMT_YUV444P, 49, 13, 0, 0);
        AVFrame *dst = sws_test_picture_layout(fmt, width, 19, reverse ? 15 : 0, 1, SWS_TEST_TIGHT);
        SwsContext *c = sws_getContext(49, 13, AV_PIX_FMT_YUV444P, width, 19, fmt,
                                      SWS_BICUBIC, NULL, NULL, NULL);
        if (!c) abort();
        if (backed && sws_frame_start(c, dst, src) < 0) abort();
        int count = sws_scale(c, (const uint8_t * const *)src->data, src->linesize, 0, 13,
                              dst->data, dst->linesize);
        int ret[] = {count, count};
        sws_test_write_frame(dst, ret);
        unsigned planes = av_pix_fmt_count_planes(fmt);
        fputc(planes, stdout);
        for (unsigned p = 0; p < planes; ++p) {
            const AVBufferRef *buf = dst->buf[p];
            fwrite(buf->data, 1, 64, stdout);
            fwrite(buf->data + buf->size - 64, 1, 64, stdout);
        }
        if (backed) sws_frame_end(c);
        sws_freeContext(c);
        av_frame_free(&src);
        av_frame_free(&dst);
        fflush(stdout);
    }
    return ferror(stdout);
}
