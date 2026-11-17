/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/pixdesc.h"
#include "libavutil/cpu.h"
#include "libswscale/swscale_internal.h"

static const char *const formats[] = {
    "rgba", "argb", "bgra", "abgr", "rgb24", "bgr24", "rgb565le", "rgb565be",
    "bgr565le", "bgr565be", "rgb555le", "rgb555be", "bgr555le", "bgr555be",
    "rgb444le", "rgb444be", "bgr444le", "bgr444be", "rgb8", "bgr8", "rgb4", "bgr4",
    "rgb4_byte", "bgr4_byte", "x2rgb10le", "x2rgb10be", "x2bgr10le", "x2bgr10be",
};

#if HAVE_MMX_INLINE
/* Let stock libswscale build its packed filter tables from the same private
 * horizontal rows that the checked callback sees through the regular ABI. */
static void setup_filtered(SwsInternal *c, const int16_t *rows[4][4], const int16_t *lw,
                           const int16_t *cw, int mode, int width, int yp, int cp, int y)
{
    SwsSlice slice = { 0 };
    int32_t positions[2] = { 0 };
    int16_t lum[2][4], chr[2][4];
    for (int i = 0; i < 2; i++) {
        memcpy(lum[i], lw, sizeof(lum[i]));
        memcpy(chr[i], cw, sizeof(chr[i]));
    }
    for (int p = 0; p < 4; p++) slice.plane[p].line = (uint8_t **)rows[p];
    c->slice = &slice;
    c->numSlice = 2;
    c->chrDstVSubSample = 0;
    c->chrSrcH = c->opts.src_h = 4;
    c->vLumFilterPos = c->vChrFilterPos = positions;
    c->vLumFilterSize = c->vChrFilterSize = 4;
    c->vLumFilter = lum[0];
    c->vChrFilter = chr[0];
    c->dstW_mmx = width;
    c->uv_offx2 = (uintptr_t)rows[2][0] - (uintptr_t)rows[1][0];
    memset(c->lumMmxFilter, 0, sizeof(c->lumMmxFilter));
    memset(c->chrMmxFilter, 0, sizeof(c->chrMmxFilter));
    memset(c->alpMmxFilter, 0, sizeof(c->alpMmxFilter));
    ff_updateMMXDitherTables(c, y);
    if (mode == 2) {
        c->lumMmxFilter[2] = c->lumMmxFilter[3] = (4096 - yp) * 0x10001;
        c->chrMmxFilter[2] = c->chrMmxFilter[3] = (4096 - cp) * 0x10001;
    }
}
#endif

int main(int argc, char **argv)
{
    int filtered = argc == 2 && (!strcmp(argv[1], "--filtered") || !strcmp(argv[1], "--lsx"));
#if ARCH_LOONGARCH
    if (argc == 2 && !strcmp(argv[1], "--lsx"))
        av_force_cpu_flags(av_get_cpu_flags() & ~AV_CPU_FLAG_LASX);
#endif
#if !(HAVE_MMX_INLINE || ARCH_PPC || ARCH_LOONGARCH)
    if (filtered) return 0;
#endif
    const int widths[] = {1, 8, 23, 34};
    const int mix[][2] = {{0, 0}, {913, 3477}, {4096, 4096}};
    const int16_t weights[][4] = {{4096, 0, 0, 0}, {-480, 2208, 2944, -576},
                                  {160, -896, 3136, 1696}};
    int16_t values[4][4][72];
    const int16_t *planes[4][4];
    for (int p = 0; p < 4; p++)
        for (int t = 0; t < 4; t++) {
            planes[p][t] = values[p][t];
            for (int x = 0; x < 72; x++) {
                int code = (x * 83 + t * 107 + p * 57 + x * x) % 254;
                values[p][t][x] = (code - 3) * 128 + ((p * 59 + t * 17 + x * 37) & 127);
            }
        }
    for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); f++) {
        enum AVPixelFormat fmt = av_get_pix_fmt(formats[f]);
        if (fmt == AV_PIX_FMT_NONE || !sws_isSupportedOutput(fmt)) continue;
        if (argc == 2 && !strcmp(argv[1], "--formats")) { puts(formats[f]); continue; }
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
#if HAVE_MMX_INLINE
        if (filtered && fmt != AV_PIX_FMT_RGB555 && fmt != AV_PIX_FMT_RGB565 &&
            fmt != AV_PIX_FMT_BGR24 && fmt != AV_PIX_FMT_RGB32 && fmt != AV_PIX_FMT_BGR32) continue;
#endif
        for (int profile = 0; profile <= 1; profile++)
        for (int alpha = 0; alpha <= !!(desc->flags & AV_PIX_FMT_FLAG_ALPHA); alpha++) {
            int full = profile && !(filtered && HAVE_MMX_INLINE);
            int flags = SWS_BICUBIC | (profile ? (filtered && HAVE_MMX_INLINE ? SWS_ACCURATE_RND : SWS_FULL_CHR_H_INT) : 0);
            enum AVPixelFormat src = filtered ? (alpha ? AV_PIX_FMT_YUVA420P : AV_PIX_FMT_YUV420P)
                                              : (alpha ? AV_PIX_FMT_YUVA444P : AV_PIX_FMT_YUV444P);
            SwsContext *sws = sws_getContext(53, 9, src, 70, 13, fmt, flags, NULL, NULL, NULL);
            if (!sws) abort();
            SwsInternal *c = sws_internal(sws);
            if (c->nb_slice_ctx) c = sws_internal(c->slice_ctx[0]);
            yuv2planar1_fn p1 = NULL;
            yuv2planarX_fn px = NULL;
            yuv2interleavedX_fn nv = NULL;
            yuv2packed1_fn one = NULL;
            yuv2packed2_fn two = NULL;
            yuv2packedX_fn many = NULL;
            yuv2anyX_fn any = NULL;
            ff_sws_init_output_funcs(c, &p1, &px, &nv, &one, &two, &many, &any);
#if HAVE_MMX_INLINE
            SwsInternal configured;
#endif
            if (filtered) {
#if HAVE_MMX_INLINE
                one = c->yuv2packed1 == one ? NULL : c->yuv2packed1;
                two = c->yuv2packed2 == two ? NULL : c->yuv2packed2;
                many = c->yuv2packedX == many ? NULL : c->yuv2packedX;
#else
                one = c->yuv2packed1;
                two = c->yuv2packed2;
                many = c->yuv2packedX;
#endif
#if HAVE_MMX_INLINE
                configured = *c;
                c = &configured;
#endif
            }
            for (unsigned wi = 0; wi < sizeof(widths) / sizeof(*widths); wi++) {
                int w = widths[wi];
                for (int d = 0; d <= (full && f >= 18 && f <= 23 ? 5 : 0); d++) {
                    c->opts.dither = d;
                    for (int mode = 1; mode <= 3; mode++)
                    for (int trial = 0; trial < 3; trial++) {
                        if ((mode == 1 && !one) || (mode == 2 && !two) || (mode == 3 && !many)) continue;
                        for (int p = 0; p < 3; p++)
                            for (int x = 0; x < w + 3; x++)
                                c->dither_error[p][x] = ((p * 43 + x * 61 + 17) % 121) - 60;
                        for (int y = trial; y < trial + 2; y++) {
                            _Alignas(16) uint8_t bytes[4 * 36 + 48];
#if HAVE_MMX_INLINE
                            if (filtered)
                                setup_filtered(c, planes, weights[trial], weights[(trial + 1) % 3], mode, w,
                                               mix[trial][0], mix[trial][1], y & 1);
#endif
                            memset(bytes, 0x9b, sizeof(bytes));
                            uint8_t *dst = bytes + 16;
                            if (mode == 1) one(c, planes[0][0], planes[1], planes[2], planes[3][0], dst,
                                               w, mix[trial][1], y);
                            if (mode == 2) two(c, planes[0], planes[1], planes[2], planes[3], dst,
                                               w, mix[trial][0], mix[trial][1], y);
                            if (mode == 3) many(c, weights[trial], planes[0], 4, weights[(trial + 1) % 3],
                                                planes[1], planes[2], 4, planes[3], dst, w, y);
                            uint32_t size = sizeof(bytes) + 3 * (w + 3) * sizeof(int);
                            uint32_t header[] = {fmt, profile, alpha, w, d, mode, trial, (unsigned)y, size};
                            fwrite(header, sizeof(header), 1, stdout);
                            fwrite(bytes, sizeof(bytes), 1, stdout);
                            for (int p = 0; p < 3; p++) fwrite(c->dither_error[p], sizeof(int), w + 3, stdout);
                        }
                    }
                }
            }
            sws_freeContext(sws);
        }
    }
    return ferror(stdout);
}
