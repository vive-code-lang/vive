/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run each case in a child process. Stock may touch the protected page. */
#include "../test_guard.h"
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    const int source_edge = !strcmp(argv[1], "source");
    const int guarded = atoi(argv[2]), flipped = atoi(argv[4]), plane = atoi(argv[5]);
    const enum AVPixelFormat target = av_get_pix_fmt(argv[3]);
    const int w = source_edge ? 32 : 7, h = source_edge ? 4 : 2, rows = source_edge ? 1 : h;
    const enum AVPixelFormat input = source_edge ? AV_PIX_FMT_YUV422P : AV_PIX_FMT_YUV420P;
    const int planes = av_pix_fmt_count_planes(target);
    int ss[4] = {128, 64, 64, 0}, ds[4] = {0};
    uint8_t ybuf[1024], uv[2][512], output[3][2048];
    uint8_t *y = source_edge && guarded ? sws_test_guarded_end(w + 16) : ybuf;
    for (int i = 0; i < (source_edge && guarded ? w + 16 : (int)sizeof(ybuf)); i++)
        y[i] = i * 179 + 17;
    for (int i = 0; i < sizeof(uv[0]); i++) {
        uv[0][i] = i * 7 + 43;
        uv[1][i] = i * 173 + 19;
    }
    uint8_t *dst[4] = {0};
    for (int p = 0; p < planes; ++p) {
        int pitch = av_image_get_linesize(target, w, p);
        uint8_t *base = !source_edge && guarded && p == plane ? sws_test_guarded_end(pitch * h) : output[p] + 256;
        memset(base, 0xd9, pitch * h);
        dst[p] = base + (flipped ? (h-1) * pitch : 0);
        ds[p] = flipped ? -pitch : pitch;
    }
    const uint8_t *src[4] = {y, uv[0], uv[1], NULL};
    if (source_edge) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    struct SwsContext *s = sws_getContext(w, h, input, w, h, target, SWS_BILINEAR, NULL, NULL, NULL);
    if (!s) return 3;
    int count = sws_scale(s, src, ss, 0, rows, dst, ds);
    sws_freeContext(s);
    if (count != rows) return 4;
    for (int p = 0; p < planes; ++p) {
        const int width = abs(ds[p]);
        for (int j = 0; j < rows; ++j)
            fwrite(dst[p] + (ptrdiff_t)j * ds[p], 1, width, stdout);
        if (source_edge && guarded)
            for (int j = rows; j < h; ++j)
                for (int x = 0; x < width; ++x)
                    if (dst[p][(ptrdiff_t)j * ds[p] + x] != 0xd9) return 5;
    }
    return ferror(stdout) != 0;
}
