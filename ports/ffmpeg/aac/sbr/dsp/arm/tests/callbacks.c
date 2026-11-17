/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/sbrdsp.h"
#include "libavutil/intfloat.h"
#include "aac_sbrdsp_arm.h"

typedef struct Buffers {
    float z[320], a[72], b[72], dst[136], out[68][2], x[44][2];
    float high[52][40][2], gain[52], tone[52], phi[3][2][2], alpha[2][4];
} Buffers;
static _Alignas(32) Buffers a, b;
static uint32_t seed = 928911;
static int checks;

static void initialize(int profile)
{
    const uint32_t boundaries[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000,
                                   0x80800000, 0x3f7fffff, 0x3f800001, 0xbf800000};
    const uint32_t special[] = {0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000,
                                0xff800000, 0x7fc12345, 0xffc54321, 0x7fa00001};
    for (size_t i = 0; i < sizeof(a); i += 4) {
        seed = seed * 1664525u + 1013904223u;
        uint32_t bits = (seed & 0x807fffff) | ((112 + seed % 26) << 23);
        if (profile == 1)
            bits = boundaries[(seed >> 12) % (sizeof(boundaries) / sizeof(*boundaries))];
        if (profile == 2)
            bits = special[(seed >> 12) % (sizeof(special) / sizeof(*special))];
        memcpy((char *)&a + i, &bits, 4);
    }
    for (int i = 1; i < 52; i += 3)
        a.tone[i] = 0.f;
    memcpy(&b, &a, sizeof(a));
}

static void expect(const char *name, int n, int mode, int profile,
                   const void *original, const void *result, size_t bytes)
{
    if (memcmp(original, result, bytes)) {
        for (size_t i = 0; i < bytes; i += 4) {
            uint32_t x, y;
            memcpy(&x, (const char *)original + i, 4);
            memcpy(&y, (const char *)result + i, 4);
            if (x != y) {
                fprintf(stderr, "%s n=%d mode=%d profile=%d word=%zu: stock %08x checked %08x\n",
                        name, n, mode, profile, i / 4, x, y);
                exit(1);
            }
        }
    }
    ++checks;
}

static unsigned selected(const SBRDSPContext *d, const SBRDSPContext *s)
{
#define CHANGED(member, bit) ((unsigned)(d->member != s->member) << (bit))
    return CHANGED(sum64x5,0) | CHANGED(sum_square,1) | CHANGED(neg_odd_64,2) |
           CHANGED(qmf_pre_shuffle,3) | CHANGED(qmf_post_shuffle,4) | CHANGED(qmf_deint_neg,5) |
           CHANGED(qmf_deint_bfly,6) | CHANGED(autocorrelate,7) | CHANGED(hf_gen,8) |
           CHANGED(hf_g_filt,9) | CHANGED(hf_apply_noise[0],10) | CHANGED(hf_apply_noise[1],11) |
           CHANGED(hf_apply_noise[2],12) | CHANGED(hf_apply_noise[3],13);
#undef CHANGED
}

int main(void)
{
    const int sizes[] = {1, 2, 3, 8, 15, 28, 31, 32, 47, 48};
    SBRDSPContext base, stock, checked;
    av_force_cpu_flags(0);
    ff_sbrdsp_init(&base);
    checked = stock = base;
    ff_sbrdsp_arm_surface(&checked);
    if (selected(&checked, &base))
        return 2;
    av_force_cpu_flags(AV_CPU_FLAG_NEON);
    ff_sbrdsp_init_arm(&stock);
    ff_sbrdsp_arm_surface(&checked);
    if (selected(&stock, &base) != 0x3fff || selected(&checked, &base) != 0x3fff)
        return 2;
#define MATCH(member, size, mode) expect(#member, size, mode, profile, a.member, b.member, sizeof(a.member))
    for (int profile = 0; profile < 3; ++profile) {
        initialize(profile);
        stock.sum64x5(a.z); checked.sum64x5(b.z); MATCH(z, 64, 0);
        stock.neg_odd_64(a.a); checked.neg_odd_64(b.a); MATCH(a, 64, 1);
        stock.qmf_pre_shuffle(a.z); checked.qmf_pre_shuffle(b.z); MATCH(z, 64, 2);
        stock.qmf_post_shuffle(a.out, a.z); checked.qmf_post_shuffle(b.out, b.z); MATCH(out, 32, 3);
        stock.qmf_deint_neg(a.dst, a.a); checked.qmf_deint_neg(b.dst, b.a); MATCH(dst, 64, 4);
        stock.qmf_deint_bfly(a.dst, a.a, a.b); checked.qmf_deint_bfly(b.dst, b.a, b.b); MATCH(dst, 64, 5);
        stock.autocorrelate(a.x, a.phi); checked.autocorrelate(b.x, b.phi); MATCH(phi, 40, 0);
        for (int j = 0; j < sizeof(sizes) / sizeof(*sizes); ++j) {
            int n = sizes[j], start = 2 + 2 * (j % 3);
            initialize(profile);
            if (n <= 32) {
                float x = stock.sum_square(a.x, n), y = checked.sum_square(b.x, n);
                expect("energy", n, 0, profile, &x, &y, 4);
                stock.hf_gen(a.out, a.x, a.alpha[0], a.alpha[1], a.gain[0], start, start + n);
                checked.hf_gen(b.out, b.x, b.alpha[0], b.alpha[1], b.gain[0], start, start + n);
                MATCH(out,n,6);
            }
            int slot = j == 8 ? 39 : j * 5 % 40;
            stock.hf_g_filt(a.out, a.high, a.gain, n, slot);
            checked.hf_g_filt(b.out, b.high, b.gain, n, slot);
            MATCH(out,n,7);
            for (int phase = 0; phase < 4; ++phase) {
                for (int kx = 14; kx < 16; ++kx) {
                    initialize(profile);
                    stock.hf_apply_noise[phase](a.out, a.tone, a.gain, 510 - j, kx, n);
                    checked.hf_apply_noise[phase](b.out, b.tone, b.gain, 510 - j, kx, n);
                    MATCH(out,n,phase * 2 + (kx & 1));
                }
            }
        }
    }
#undef MATCH
    printf("ARMv7 NEON: 14 registered callbacks and %d complete results match stock\n", checks);
    return 0;
}
