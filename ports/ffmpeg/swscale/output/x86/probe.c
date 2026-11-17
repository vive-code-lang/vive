/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libswscale/swscale_internal.h"

#if ARCH_X86
#define TAPS 6
static _Alignas(64) int16_t lo[TAPS][192], uv[TAPS][192];
static _Alignas(64) int32_t hi[TAPS][192];
static _Alignas(64) uint8_t packed[(TAPS + 1) * 16], dst[336];
static const int16_t coeff[TAPS] = { -871, 2033, 2873, -206, 53, 214 };
static const uint8_t dither[8] = { 3, 98, 59, 126, 90, 28, 110, 47 };

static void exercise(SwsInternal *c, int mask, int fmt, int flags)
{
    const int widths[] = { 1, 7, 15, 17, 31, 32, 63, 64, 65, 120, 129 };
    for (int p = 0; p < 2; ++p) {
        const int16_t *r[TAPS], *v[TAPS];
        for (int t = 0; t < TAPS; ++t) {
            const int16_t *start = c->dstBpc == 16 ? (const int16_t *)hi[t] : lo[t];
            r[t] = start + (p ? 16 : 0);
            v[t] = uv[t];
            memcpy(packed + t * 16, &start, sizeof(start));
            for (int j = 0; j < 4; ++j)
                memcpy(packed + t * 16 + 8 + 2 * j, coeff + t, sizeof(*coeff));
        }
        for (unsigned i = 0; i < sizeof(widths) / sizeof(*widths); ++i) {
            int w = widths[i];
            for (int off = 0; off < 2; ++off) {
                for (int mode = 0; mode < 3; ++mode) {
                    memset(dst, 0xad, sizeof(dst));
                    if (mode == 0) {
                        c->yuv2plane1(r[0], dst + off, w, dither, p ? 3 : 0);
                    } else if (mode == 1) {
                        const int16_t *f = c->use_mmx_vfilter ? (const int16_t *)packed : coeff;
                        c->yuv2planeX(f, TAPS, r, dst + off, w, dither,
                                      p ? (c->use_mmx_vfilter ? 16 : 3) : 0);
                    } else {
                        if (!c->yuv2nv12cX)
                            continue;
                        c->yuv2nv12cX(fmt, dither, coeff, TAPS, r, v, dst + off, w);
                    }
                    uint32_t desc[] = { mask, fmt, flags, mode, w, off, p };
                    fwrite(desc, sizeof(desc), 1, stdout);
                    fwrite(dst, sizeof(dst), 1, stdout);
                }
            }
        }
    }
}

int main(void)
{
    const int native = av_get_cpu_flags();
    const int mmx = AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT;
    const int sse2 = mmx | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2;
    const int masks[] = { 0, mmx, sse2, sse2 | AV_CPU_FLAG_SSE3, native };
    const int formats[] = { AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P9LE, AV_PIX_FMT_YUV444P10LE,
                            AV_PIX_FMT_YUV444P16LE, AV_PIX_FMT_NV12, AV_PIX_FMT_NV21 };
    const int flags[] = { SWS_BICUBIC, SWS_BICUBIC | SWS_ACCURATE_RND, SWS_BICUBIC | SWS_BITEXACT };
    uint32_t random = 1;
    for (int t = 0; t < TAPS; ++t)
        for (int x = 0; x < 192; ++x) {
            random = 1664525U * random + 1013904223U;
            lo[t][x] = random >> 16;
            uv[t][x] = random;
            hi[t][x] = x % 11 == 0 ? INT32_MAX - 2 : x % 7 == 0 ? INT32_MIN : (int32_t)random;
        }
    for (unsigned m = 0; m < sizeof(masks) / sizeof(*masks); ++m) {
        av_force_cpu_flags(masks[m] & native);
        for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); ++f)
            for (unsigned h = 0; h < sizeof(flags) / sizeof(*flags); ++h) {
                SwsContext *ctx = sws_getContext(49, 17, AV_PIX_FMT_YUV444P,
                                                 33, 13, formats[f], flags[h], NULL, NULL, NULL);
                if (!ctx) return 1;
                exercise(sws_internal(ctx), m, formats[f], flags[h]);
                sws_freeContext(ctx);
            }
    }
    return ferror(stdout) ? 1 : 0;
}
#else
int main(void) { return 0; }
#endif
