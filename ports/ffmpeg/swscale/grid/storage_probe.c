/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include "libswscale/swscale_internal.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    const enum AVPixelFormat pairs[][2] = {
        {AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAYF32}, {AV_PIX_FMT_YUV420P, AV_PIX_FMT_GRAYF32},
        {AV_PIX_FMT_GRAY16, AV_PIX_FMT_GRAY8}, {AV_PIX_FMT_RGB24, AV_PIX_FMT_YUV444P12},
        {AV_PIX_FMT_PAL8, AV_PIX_FMT_RGBA64}, {AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV420P16},
        {AV_PIX_FMT_GBRPF32, AV_PIX_FMT_GBRP16}, {AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY8}
    };
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const int widths[] = {7, 16, 65, 127};
    for (size_t mode = 0; mode < FF_ARRAY_ELEMS(modes); mode++) {
        if (fesetround(modes[mode])) return 3;
        for (size_t p = 0; p < FF_ARRAY_ELEMS(pairs); p++)
            for (size_t i = 0; i < FF_ARRAY_ELEMS(widths); i++) {
                int w = widths[i], dw = i % 2 ? w + 3 : w;
                feclearexcept(FE_ALL_EXCEPT);
                feraiseexcept(FE_DIVBYZERO);
                SwsContext *ctx = sws_getContext(w, 7, pairs[p][0], dw, 7, pairs[p][1], SWS_BILINEAR,
                                                 NULL, NULL, NULL);
                if (!ctx) return 4;
                SwsInternal *c = sws_internal(ctx);
                int state[] = {c->srcBpc, c->dstBpc, c->srcFormatBpp, c->dstFormatBpp, c->chrSrcW,
                               c->chrDstW, c->lumXInc, c->chrXInc, !!c->formatConvBuffer, fetestexcept(FE_ALL_EXCEPT)};
                fwrite(state, sizeof(state), 1, stdout);
                fwrite(c->uint2float_lut, sizeof(c->uint2float_lut), 1, stdout);
                sws_freeContext(ctx);
            }
    }
    return 0;
}
