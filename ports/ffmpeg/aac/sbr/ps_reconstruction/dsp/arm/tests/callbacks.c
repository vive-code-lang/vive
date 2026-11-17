/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacpsdsp.h"
#if ARCH_ARM
#include "libavutil/arm/cpu.h"
#define ff_psdsp_init_arm checked_init
#else
#include "libavutil/aarch64/cpu.h"
#define ff_psdsp_init_aarch64 checked_init
#endif
#include "aac_psneon_adapter.h"
#undef ff_psdsp_init_arm
#undef ff_psdsp_init_aarch64

typedef struct Buffers {
    float src[40][2], gain[40], h[2][4], step[2][4];
    float filter[12][8][2], dst[40][2], power[40];
    float l[40][2], r[40][2], filtered[384][2];
    float qmf[2][38][64], bands[64][32][2];
} Buffers;
static _Alignas(32) Buffers a, b;
static uint32_t seed = 0x8a265d27;
static unsigned comparisons;

static void initialize(int profile)
{
    static const uint32_t edges[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff,
        0x00800000, 0x80800000, 0x34000001, 0x3f7fffff, 0x3f800001, 0xbf800001, 0xbf800000};
    static const uint32_t exceptional[] = {0, 0x80000000, 0x3f800000, 0xbf800000,
        0x7f800000, 0xff800000, 0x7fc12345, 0xffc54321, 0x7fa00001, 0xff900003};
    for (size_t i = 0; i < sizeof(a); i += 4) {
        seed = seed * 1664525u + 1013904223u;
        uint32_t bits = (seed & 0x807fffff) | ((108 + seed % 34) << 23);
        if (profile == 1)
            bits = edges[(seed >> 8) % (sizeof(edges) / sizeof(*edges))];
        if (profile == 2)
            bits = exceptional[(seed >> 8) % (sizeof(exceptional) / sizeof(*exceptional))];
        memcpy((unsigned char *)&a + i, &bits, 4);
    }
    memcpy(&b, &a, sizeof(a));
}

static void compare(const char *label, int first, int second, int profile,
                    const void *expected, const void *actual, size_t size)
{
    if (memcmp(expected, actual, size)) {
        for (size_t i = 0; i < size; i += 4) {
            uint32_t x, y;
            memcpy(&x, (const char *)expected + i, 4);
            memcpy(&y, (const char *)actual + i, 4);
            if (x != y) {
                fprintf(stderr, "%s (%d,%d), profile %d, word %zu: stock %08x, Surface %08x\n",
                        label, first, second, profile, i / 4, x, y);
                exit(1);
            }
        }
    }
    ++comparisons;
}

static unsigned installed(const PSDSPContext *d, const PSDSPContext *base)
{
    return (d->add_squares != base->add_squares) |
           (d->mul_pair_single != base->mul_pair_single) << 1 |
           (d->hybrid_analysis != base->hybrid_analysis) << 2 |
           (d->stereo_interpolate[0] != base->stereo_interpolate[0]) << 3 |
           (d->hybrid_synthesis_deint != base->hybrid_synthesis_deint) << 4 |
           (d->stereo_interpolate[1] != base->stereo_interpolate[1]) << 5 |
           (d->decorrelate != base->decorrelate) << 6 |
           (d->hybrid_analysis_ileave != base->hybrid_analysis_ileave) << 7;
}

int main(void)
{
    PSDSPContext base, stock, checked;
    av_force_cpu_flags(0);
    ff_psdsp_init(&base);
    checked = stock = base;
    checked_init(&checked);
    if (installed(&checked, &base))
        return 2;
    av_force_cpu_flags(AV_CPU_FLAG_NEON);
#if ARCH_ARM
    ff_psdsp_init_arm(&stock);
#else
    ff_psdsp_init_aarch64(&stock);
#endif
    checked_init(&checked);
    unsigned mask = installed(&stock, &base);
    if (installed(&checked, &base) != mask || mask != (ARCH_ARM ? 31 : 47))
        return 2;
    const int lens[] = {1, 3, 4, 7, 8, 15, 31, 32};
    const int widths[] = {4, 8, 12}, strides[] = {1, 32, -2};
    for (int profile = 0; profile < 3; ++profile) {
        for (int t = 0; t < sizeof(lens) / sizeof(*lens); ++t) {
            int n = lens[t];
            initialize(profile);
            stock.add_squares(a.power, a.src, n);
            checked.add_squares(b.power, b.src, n);
            compare("energy", n, 0, profile, a.power, b.power, sizeof(a.power));
            for (int off = 0; off < 2; ++off) {
                stock.mul_pair_single(a.dst, a.src + off, a.gain, n);
                checked.mul_pair_single(b.dst, b.src + off, b.gain, n);
                compare("scale", n, off, profile, a.dst, b.dst, sizeof(a.dst));
            }
            int phases = ARCH_ARM ? 1 : 2;
            for (int phase = 0; phase < phases; ++phase) {
                initialize(profile);
                stock.stereo_interpolate[phase](a.l, a.r, a.h, a.step, n);
                checked.stereo_interpolate[phase](b.l, b.r, b.h, b.step, n);
                compare("left", n, phase, profile, a.l, b.l, sizeof(a.l));
                compare("right", n, phase, profile, a.r, b.r, sizeof(a.r));
            }
        }
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                int n = widths[i], stride = strides[j], origin = stride < 0 ? (1 - n) * stride : 1;
                initialize(profile);
                stock.hybrid_analysis(a.filtered + origin, a.src, a.filter, stride, n);
                checked.hybrid_analysis(b.filtered + origin, b.src, b.filter, stride, n);
                compare("hybrid", n, stride, profile, a.filtered, b.filtered, sizeof(a.filtered));
            }
        }
#if ARCH_ARM
        for (int start = 3; start <= 5; start += 2) {
            initialize(profile);
            stock.hybrid_synthesis_deint(a.qmf, a.bands, start, 32);
            checked.hybrid_synthesis_deint(b.qmf, b.bands, start, 32);
            compare("deinterleave", start, 32, profile, a.qmf, b.qmf, sizeof(a.qmf));
        }
#endif
    }
    printf("%s NEON: five selected slots, %u full result buffers match stock assembly\n",
           ARCH_ARM ? "ARMv7" : "AArch64", comparisons);
    return 0;
}
