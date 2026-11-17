/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/mpegaudiodsp.h"

bool vive_mp3_imdct_float(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
void reference_granule(MPADSPContext *, float *, float *, float *, unsigned, unsigned);

enum { LINES = 576, BYTES = LINES * 4 };

static uint32_t bits(float v)
{
    uint32_t u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

static float value(uint32_t u)
{
    float v;
    memcpy(&v, &u, sizeof(v));
    return v;
}

static uint32_t next(uint32_t *state)
{
    *state = *state * UINT32_C(1664525) + UINT32_C(1013904223);
    return *state;
}

static void wire(uint8_t *dst, const float *src, unsigned n, int big)
{
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = 0; j < 4; ++j)
            dst[4*i+j] = bits(src[i]) >> (8 * (big ? 3-j : j));
}

static int check_words(const char *plane, const uint8_t *dst, const float *src,
                       unsigned frame, int cpu, int big)
{
    uint8_t ref[BYTES];
    wire(ref, src, LINES, big);
    for (unsigned i = 0; i < LINES; ++i) {
        if (!memcmp(dst + 4*i, ref + 4*i, 4))
            continue;
        uint32_t actual = 0;
        for (unsigned j = 0; j < 4; ++j)
            actual |= (uint32_t)dst[4*i+j] << (8 * (big ? 3-j : j));
        fprintf(stderr, "frame=%u cpu=%d big=%d %s[%u] stock=%08"PRIx32" checked=%08"PRIx32"\n",
                frame, cpu, big, plane, i, bits(src[i]), actual);
        return 0;
    }
    return 1;
}

static int probe(int cpu, int big, int fused)
{
    static const unsigned bands[] = {32, 2, 3, 4, 5, 7, 8, 11, 15, 16, 29, 30, 31};
    _Alignas(32) float source[LINES], history[LINES] = {0}, out[LINES];
    uint8_t hybrid[BYTES], overlap[BYTES] = {0}, samples[BYTES], wins[8*40*4], scratch[144];
    MPADSPContext dsp;
    av_force_cpu_flags(cpu);
    ff_mpadsp_init(&dsp);
    int vector = dsp.imdct36_blocks_float != ff_imdct36_blocks_float;
    wire(wins, &ff_mdct_win_float[0][0], 8*40, big);
    uint32_t state = 1729;
    unsigned frames = 0;
    for (unsigned group = 0; group < 5; ++group) {
        for (unsigned b = 0; b < sizeof(bands)/sizeof(*bands); ++b) {
            for (unsigned block = 0; block < 4; ++block) {
                for (unsigned mixed = 0; mixed < 2; ++mixed, ++frames) {
                    unsigned limit = bands[b];
                    memset(source, 0, sizeof(source));
                    for (unsigned i = 0; i < limit*18; ++i) {
                        uint32_t r = next(&state);
                        uint32_t u;
                        switch (group) {
                        case 0: u = (r & 0x807fffff) | ((105 + (r%33)) << 23); break;
                        case 1: u = r & 0x80000000; break;
                        case 2: u = r & 0x807fffff; break;
                        case 3: u = (i == limit*18-1) ? 0x3f800000u : 0; break;
                        default: u = 0; break;
                        }
                        source[i] = value(u);
                    }
                    if (group == 1) source[limit*18-1] = value(0x80000000);
                    if (group == 4) limit = 2;
                    wire(hybrid, source, LINES, big);
                    memset(samples, 0xa5, sizeof(samples));
                    reference_granule(&dsp, source, history, out, block, mixed);
                    uint64_t active = UINT64_MAX;
                    if (!vive_mp3_imdct_float(hybrid, BYTES, overlap, BYTES, samples, BYTES,
                            wins, sizeof(wins), scratch, sizeof(scratch), block, mixed, big,
                            vector, fused, &active) || active != limit) {
                        fprintf(stderr, "frame=%u refused or wrong active band: %"PRIu64" vs %u\n",
                                frames, active, limit);
                        return 0;
                    }
                    if (!check_words("hybrid", hybrid, source, frames, cpu, big) ||
                        !check_words("overlap", overlap, history, frames, cpu, big) ||
                        !check_words("samples", samples, out, frames, cpu, big)) return 0;
                }
            }
        }
    }
    assert(!fesetround(FE_UPWARD));
    uint64_t active = 0x12345;
    assert(!vive_mp3_imdct_float(hybrid,BYTES,overlap,BYTES,samples,BYTES,wins,sizeof(wins),
                                 scratch,sizeof(scratch),0,0,big,vector,fused,&active));
    assert(!fesetround(FE_TONEAREST));
    assert(active == 0x12345 && check_words("refused overlap", overlap, history, frames, cpu, big)
           && check_words("refused input", hybrid, source, frames, cpu,big)
           && check_words("refused output", samples, out, frames, cpu,big));
    printf("dispatch=%d order=%d endian=%d %u consecutive granules, three planes and FP refusal\n",
           cpu, vector, big, frames);
    return 1;
}

int main(int argc, char **argv)
{
    assert(argc >= 2);
    const int sse2 = AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2;
    int cpus[] = { 0, -1, sse2, sse2 | AV_CPU_FLAG_SSE3,
                   sse2 | AV_CPU_FLAG_SSE3 | AV_CPU_FLAG_SSSE3 };
    unsigned count = 2;
#if ARCH_X86
    count = sizeof(cpus)/sizeof(*cpus);
#endif
    if (argc == 3) { cpus[0] = atoi(argv[2]); count = 1; }
    int supported = av_get_cpu_flags();
    for (unsigned i = 0; i < count; ++i) {
        if (cpus[i] > 0 && (cpus[i] & supported) != cpus[i]) continue;
        for (int big = 0; big < 2; ++big)
            if (!probe(cpus[i],big,atoi(argv[1]))) return 1;
    }
    return 0;
}
