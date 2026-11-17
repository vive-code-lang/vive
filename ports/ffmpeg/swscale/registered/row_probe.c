/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the intermediates of callbacks chosen by a real SwsContext. The
 * sentinel tail exposes each callback's actual write footprint. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

static void cpu_policy(const char *name)
{
    int caps = av_get_cpu_flags();
    if (!strcmp(name, "scalar")) av_force_cpu_flags(0);
#if ARCH_LOONGARCH
    if (!strcmp(name, "lsx")) av_force_cpu_flags(caps & AV_CPU_FLAG_LSX);
#elif ARCH_PPC
    if (!strcmp(name, "altivec")) av_force_cpu_flags(caps & AV_CPU_FLAG_ALTIVEC);
#endif
#if ARCH_X86
    int base = AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2;
    if (!strcmp(name, "sse2")) av_force_cpu_flags(caps & base);
    if (!strcmp(name, "ssse3")) av_force_cpu_flags(caps & (base | AV_CPU_FLAG_SSE3 | AV_CPU_FLAG_SSSE3));
    if (!strcmp(name, "sse4")) av_force_cpu_flags(caps & (base | AV_CPU_FLAG_SSE3 | AV_CPU_FLAG_SSSE3 | AV_CPU_FLAG_SSE4));
    if (!strcmp(name, "gather")) av_force_cpu_flags(caps & ~AV_CPU_FLAG_SLOW_GATHER);
    if (!strcmp(name, "no-gather")) av_force_cpu_flags(caps | AV_CPU_FLAG_SLOW_GATHER);
#endif
}


#if defined(__linux__) && ARCH_LOONGARCH
#include "../test_guard.h"

static int lsx_filter_guard(int four)
{
    cpu_policy("lsx");
    int w = four ? 2 : 1;
    SwsContext *s = sws_getContext(four ? 5 : 8, 8, AV_PIX_FMT_GRAY8, w, 7, AV_PIX_FMT_GRAY8,
                                  four ? SWS_BICUBIC : SWS_BILINEAR, NULL, NULL, NULL);
    if (!s) return 2;
    SwsInternal *c = sws_internal(s);
    int taps = c->hLumFilterSize;
    if (taps != (four ? 4 : 8)) return 3;
    int16_t *old = c->hLumFilter;
    /* The visible samples plus initFilter's three tail rows. */
    c->hLumFilter = (int16_t *)sws_test_guarded_end((w + 3) * taps * sizeof(*old));
    memcpy(c->hLumFilter, old, (w + 3) * taps * sizeof(*old));
    uint8_t src[64];
    for (int i = 0; i < 64; i++) src[i] = 41;
    int16_t dst[16] = {0};
    c->hyScale(c, dst, w, src, c->hLumFilter, c->hLumFilterPos, taps);
    for (int i = 0; i < 16; i++)
        if (dst[i] != (i < w + 3 ? 41 * 128 : 0)) return 4;
    c->hLumFilter = old;
    sws_freeContext(s);
    return 0;
}
#endif

static void sample_row(SwsInternal *c, int plane, int mode, int shape, uint8_t *out, uint8_t *second)
{
    int w = plane ? c->chrDstW : c->opts.dst_w, sw = plane ? c->chrSrcW : c->opts.src_w;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(c->opts.src_format);
    int bits = c->srcBpc;
    if (c->srcBpc > 8 && isAnyRGB(c->opts.src_format) && desc->comp[0].depth < 16) bits = 14;
    unsigned mask = bits >= 16 ? 65535 : (1u << bits) - 1;
    if (mode == 0) {
        int taps = plane ? c->hChrFilterSize : c->hLumFilterSize;
        const int16_t *weights = plane ? c->hChrFilter : c->hLumFilter;
        const int32_t *positions = plane ? c->hChrFilterPos : c->hLumFilterPos;
        int bytes = c->srcBpc == 8 ? 1 : 2;
        uint8_t *src = av_malloc((sw + 64) * bytes);
        if (!src) abort();
        for (int x = 0; x < sw + 64; x++) {
            unsigned value = (unsigned)x * 34339u + ((unsigned)x >> 2) * 54911u + 313u;
            if (shape == 0) value &= mask;
            if (shape == 2) value = x % 5 < 2 ? mask : 0;
            if (bytes == 1) src[x] = value;
            else ((uint16_t *)src)[x] = value;
        }
#if ARCH_LOONGARCH && !CONFIG_LIBVIVE_SWSCALE
        int flags = av_get_cpu_flags();
        int padded = w < 5 && (taps == 4 || taps == 8) &&
                     (flags & AV_CPU_FLAG_LSX) && !(flags & AV_CPU_FLAG_LASX);
        int16_t weight_buf[8 * 8];
        int32_t position_buf[8];
        if (padded) {
            /* Stock issues eight lanes, while initFilter owns w+3 rows.
             * Preserve those real rows and supply backing for its overread. */
            for (int i = 0; i < 8; i++) {
                int at = FFMIN(i, w + 2);
                memcpy(weight_buf + i*taps, weights + at*taps, taps * sizeof(*weights));
                position_buf[i] = positions[at];
            }
            weights = weight_buf;
            positions = position_buf;
        }
#endif
        (plane ? c->hcScale : c->hyScale)(c, (int16_t *)out, w, src, weights, positions, taps);
#if ARCH_LOONGARCH && !CONFIG_LIBVIVE_SWSCALE
        if (padded) {
            int elem = c->dstBpc <= 14 ? 2 : 4;
            memset(out + (w + 3) * elem, 0xa5, (5 - w) * elem);
        }
#endif
        av_free(src);
    } else {
        int bytes = c->dstBpc <= 14 ? 2 : 4;
        for (int i = 0; i < w + 32; i++) {
            int32_t value = (int32_t)((unsigned)i * 130179u ^ (0xc6415029u + 1019u * shape));
            if (i % 11 == 0) value = -(1 << (bytes == 2 ? 15 : 19));
            if (i % 11 == 1) value = (1 << (bytes == 2 ? 15 : 19)) - 1;
            if (i % 11 == 2) value = -1;
            if (bytes == 2) { ((int16_t *)out)[i] = value; ((int16_t *)second)[i] = (uint16_t)~value; }
            else { ((int32_t *)out)[i] = value; ((int32_t *)second)[i] = ~value; }
        }
        if (plane) c->chrConvertRange((int16_t *)out, (int16_t *)second, w, c->chrConvertRange_coeff, c->chrConvertRange_offset);
        else c->lumConvertRange((int16_t *)out, w, c->lumConvertRange_coeff, c->lumConvertRange_offset);
    }
}

static void run(const char *sf, const char *df, int sw, int dw, int flags, int full, int mode, int shape)
{
    SwsContext *s = sws_alloc_context();
    if (!s) abort();
    s->src_w = sw; s->dst_w = dw; s->src_h = 8; s->dst_h = 7;
    s->src_format = av_get_pix_fmt(sf); s->dst_format = av_get_pix_fmt(df);
    s->src_range = full; s->dst_range = !full; s->threads = 1; s->flags = flags;
    SwsInternal *c = sws_internal(s);
    if (sws_init_context(s, NULL, NULL) < 0 || (mode == 0 ? !c->hLumFilter : !c->lumConvertRange)) {
        uint64_t none = 0; fwrite(&none, 8, 1, stdout); sws_freeContext(s); return;
    }
    const int bytes = c->dstBpc <= 14 ? 2 : 4;
    const int chroma = mode == 0 ? c->hChrFilter && c->hcScale : c->chrConvertRange != NULL;
    size_t size = 7 * sizeof(int) + (size_t)(dw + 32) * bytes;
    if (chroma) size += (size_t)(c->chrDstW + 32) * bytes * (mode == 1 ? 2 : 1);
    uint8_t header[36];
    AV_WL64(header, size);
    int fields[] = {c->srcBpc, c->dstBpc, c->hLumFilterSize, c->hChrFilterSize, dw, c->chrDstW, chroma};
    for (int i = 0; i < 7; i++) AV_WL32(header + 8 + 4*i, fields[i]);
    fwrite(header, sizeof(header), 1, stdout);
    for (int p = 0; p <= chroma; p++) {
        size_t n = (size_t)((p ? c->chrDstW : dw) + 32) * bytes;
        uint8_t *a = av_malloc(n), *b = av_malloc(n);
        if (!a || !b) abort();
        memset(a, 0xa5, n); memset(b, 0x96, n);
        sample_row(c, p, mode, shape, a, b);
#if HAVE_BIGENDIAN
        for (size_t i = 0; i < n; i += bytes) {
            if (bytes == 2) {
                AV_WL16(a + i, AV_RN16(a + i));
                AV_WL16(b + i, AV_RN16(b + i));
            } else {
                AV_WL32(a + i, AV_RN32(a + i));
                AV_WL32(b + i, AV_RN32(b + i));
            }
        }
#endif
        fwrite(a, 1, n, stdout);
        if (p && mode) fwrite(b, 1, n, stdout);
        av_free(a); av_free(b);
    }
    sws_freeContext(s);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
#if defined(__linux__) && ARCH_LOONGARCH
    if (!strcmp(argv[1], "guard-lsx-4")) return lsx_filter_guard(1);
    if (!strcmp(argv[1], "guard-lsx-8")) return lsx_filter_guard(0);
#endif
    cpu_policy(argv[1]); av_log_set_level(AV_LOG_ERROR);
    char sf[48], df[48];
    int sw, dw, flags, full, mode, shape;
    while (scanf("%47s%47s%d%d%d%d%d%d", sf, df, &sw, &dw, &flags, &full, &mode, &shape) == 8) {
        run(sf, df, sw, dw, flags, full, mode, shape);
        fflush(stdout);
    }
    return 0;
}
