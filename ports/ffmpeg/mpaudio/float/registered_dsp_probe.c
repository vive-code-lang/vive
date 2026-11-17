/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpegaudiodsp.h"
#include "libavutil/cpu.h"
#include <mp3_window_order.h>

bool vive_mp3_float_window(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_mp3_antialias_float(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mp3_aa_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_test_fused_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
void ref_antialias(uint32_t *, unsigned, unsigned);

static uint32_t next(uint32_t *seed)
{
    *seed = *seed * 1664525u + 1013904223u;
    return *seed;
}

static void samples(float *data, int n, int shape, uint32_t *seed)
{
    for (int i = 0; i < n; i++) {
        uint32_t x = next(seed);
        if (shape == 0) x = 0;
        else if (shape == 1) x &= 0x80000000u;
        else if (shape == 2) x &= 0x807fffffu;
        else x = (x & 0x807fffffu) | ((100 + x % 47) << 23);
        memcpy(data + i, &x, sizeof(x));
    }
}

static void check_window(unsigned *count)
{
    _Alignas(32) float history[1024], original[1024], dct[32], stock[64];
    float checked[32];
    uint64_t n;
    uint32_t seed = 239;
    ff_mpa_synth_init_float();
    for (int cpu = 0; cpu < 2; cpu++) {
        MPADSPContext s;
        av_force_cpu_flags(cpu ? -1 : 0);
        ff_mpadsp_init(&s);
        int scalar = s.apply_window_float == ff_mpadsp_apply_window_float;
        assert(scalar == !cpu);
        for (int shape = 0; shape < 6; shape++) for (int pos = 0; pos < 512; pos += 32)
            for (int stride = 1; stride <= 2; stride++) {
                int dither = (shape & 1) ? -3 : 0;
                samples(history, 1024, shape, &seed);
                samples(dct, 32, shape, &seed);
                memcpy(original, history, sizeof(original));
                memcpy(original + pos, dct, sizeof(dct));
                memset(stock, 0xa5, sizeof(stock));
                assert(vive_mp3_float_window((uint8_t *)(history + pos), 2048,
                       (uint8_t *)dct, 128, (uint8_t *)ff_mpa_synth_window_float, 3072,
                       (uint8_t *)checked, 128, mp3_window_order(scalar, stride),
                       (uint32_t)dither, &n) && n == 32);
                s.apply_window_float(original + pos, ff_mpa_synth_window_float, &dither, stock, stride);
                for (int i = 0; i < 32; i++) {
                    if (memcmp(checked + i, stock + i * stride, 4)) {
                        fprintf(stderr, "window mismatch cpu=%d shape=%d offset=%d stride=%d sample=%d "
                                "stock=%a checked=%a\n", cpu, shape, pos, stride, i, stock[i * stride], checked[i]);
                        assert(0);
                    }
                }
                (*count)++;
            }
    }
    memset(checked, 0xa5, sizeof(checked));
    float sentinel[32]; memcpy(sentinel, checked, sizeof(sentinel)); n = 107;
    assert(!vive_mp3_float_window((uint8_t *)history, 2048, (uint8_t *)dct, 127,
           (uint8_t *)ff_mpa_synth_window_float, 3072, (uint8_t *)checked, 128, 0, 0, &n));
    assert(!vive_mp3_float_window((uint8_t *)history, 2048, (uint8_t *)dct, 128,
           (uint8_t *)ff_mpa_synth_window_float, 3072, (uint8_t *)history, 128, 0, 0, &n));
    assert(!fesetround(FE_UPWARD));
    assert(!vive_mp3_float_window((uint8_t *)history, 2048, (uint8_t *)dct, 128,
           (uint8_t *)ff_mpa_synth_window_float, 3072, (uint8_t *)checked, 128, 0, 0, &n));
    assert(!fesetround(FE_TONEAREST));
    assert(n == 107 && !memcmp(sentinel, checked, sizeof(checked)));
}

static void check_antialias(unsigned *count)
{
    float plane[576], stock[576], before[576];
    uint8_t scratch[31 * 64];
    uint32_t seed = 239;
    uint64_t n;
    uint64_t lo, hi;
    assert(vive_mp3_aa_pair(0xc3c58000, 0x42095e6e, 0x3f7fff8d, 0xbb727b46, &lo, &hi));
    assert(lo == (MP3_SCALAR_CONTRACTION ? 0xc3c56f64 : 0xc3c56f63));
    assert(vive_test_fused_pair(0xc3c58000, 0x42095e6e, 0x3f7fff8d, 0xbb727b46, &lo, &hi));
    assert(lo == 0xc3c56f64);
    for (unsigned block = 0; block < 4; block++) for (unsigned mixed = 0; mixed < 2; mixed++)
        for (int shape = 0; shape < 32; shape++) {
            samples(plane, 576, shape, &seed);
            memcpy(stock, plane, sizeof(plane));
            ref_antialias((uint32_t *)stock, block, mixed);
            assert(vive_mp3_antialias_float((uint8_t *)plane, sizeof(plane), scratch, sizeof(scratch),
                   block, mixed, 0, &n) && n == (block == 2 ? mixed : 31));
            assert(!memcmp(stock, plane, sizeof(plane)));
            (*count)++;
        }
    memcpy(before, plane, sizeof(before)); n = 107;
    assert(!vive_mp3_antialias_float((uint8_t *)plane, sizeof(plane), scratch, 31 * 64 - 1, 0, 0, 0, &n));
    assert(!fesetround(FE_UPWARD));
    assert(!vive_mp3_antialias_float((uint8_t *)plane, sizeof(plane), scratch, sizeof(scratch), 0, 0, 0, &n));
    assert(!fesetround(FE_TONEAREST));
    assert(n == 107 && !memcmp(before, plane, sizeof(before)));
}

int main(void)
{
    unsigned windows = 0, granules = 0;
    check_window(&windows);
    check_antialias(&granules);
    printf("%u windows %u antialias granules\n", windows, granules);
    return 0;
}
