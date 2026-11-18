/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacpsdsp.h"
#include "libavutil/cpu.h"

static uint32_t state;
static int exceptional;
static void samples(void *dst, size_t bytes)
{
    float *out = dst;
    for (size_t i = 0; i < bytes / sizeof(float); ++i) {
        state = state * UINT32_C(1664525) + 1013904223;
        uint32_t bits = (state & 0x807fffff) | ((116 + (state >> 24) % 15) << 23);
        if (i % 19 == 0)
            bits &= 0x80000000;
        if (exceptional && (state >> 29) < 4) {
            static const uint32_t special[] = {
                0xffc16661, 0x7fc23332, 0, 0x80000000, 0x7f800000, 0xff800000,
                1, 0x80000001, 0x7fa34567, 0xffa71119
            };
            bits = special[(state >> 6) % 10];
        }
        memcpy(out + i, &bits, sizeof(bits));
    }
}

static void record(const char *name, int i, const void *data, size_t bytes)
{
    printf("%s %d %zu\n", name, i, bytes);
    if (fwrite(data, 1, bytes, stdout) != bytes)
        exit(1);
}

int main(int argc, char **argv)
{
    PSDSPContext scalar, dsp;
    if (argc != 3)
        return 1;
    int subset = atoi(argv[1]);
    exceptional = atoi(argv[2]);
    const int flags[] = { AV_CPU_FLAG_SSE, AV_CPU_FLAG_SSE3, AV_CPU_FLAG_SSE4, AV_CPU_FLAG_FMA3 };
    int cpu = av_get_cpu_flags(), mask = 0;
    for (int k = 0; k < 4; ++k)
        if ((subset >> k) & 1)
            mask |= flags[k];
    if (subset == 16)
        mask = cpu;
    if ((mask & cpu) != mask)
        return 77;
    av_force_cpu_flags(0);
    ff_psdsp_init(&scalar);
    av_force_cpu_flags(mask);
    ff_psdsp_init(&dsp);
    uint8_t selected[] = {
        dsp.add_squares != scalar.add_squares, dsp.mul_pair_single != scalar.mul_pair_single,
        dsp.hybrid_analysis != scalar.hybrid_analysis,
        dsp.hybrid_analysis_ileave != scalar.hybrid_analysis_ileave,
        dsp.hybrid_synthesis_deint != scalar.hybrid_synthesis_deint,
        dsp.decorrelate != scalar.decorrelate,
        dsp.stereo_interpolate[0] != scalar.stereo_interpolate[0],
        dsp.stereo_interpolate[1] != scalar.stereo_interpolate[1],
    };
    record("dispatch", mask, selected, sizeof(selected));
    state = 0x90f4c331;
    const int lengths[] = {0, 1, 3, 4, 7, 17, 31, 32};
    for (int test = 0; test < 8; ++test) {
        int n = lengths[test];
        _Alignas(32) float src[36][2], dst[36][2], gain[36], energy[36];
        _Alignas(32) float left[36][2], right[36][2], h[2][4], step[2][4];
        samples(src, sizeof(src)); samples(dst, sizeof(dst));
        samples(gain, sizeof(gain)); samples(energy, sizeof(energy));
        dsp.add_squares(energy, src, n);
        dsp.mul_pair_single(dst, src, gain, n);
        record("energy", n, energy, sizeof(energy));
        record("gain", n, dst, sizeof(dst));
        samples(left, sizeof(left)); samples(right, sizeof(right));
        samples(h, sizeof(h)); samples(step, sizeof(step));
        for (int phase = 0; phase < 2; phase++) {
            dsp.stereo_interpolate[phase](left, right, h, step, n);
            record("left", 2 * n + phase, left, sizeof(left));
            record("right", 2 * n + phase, right, sizeof(right));
        }
    }

    const int starts[] = {0, 2, 3, 5, 60, 61, 62, 63};
    for (int test = 0; test < 8; ++test) {
        _Alignas(32) float bands[64][32][2], qmf[2][38][64];
        samples(bands, sizeof(bands)); samples(qmf, sizeof(qmf));
        dsp.hybrid_analysis_ileave(bands, qmf, starts[test], lengths[test]);
        record("interleave", test, bands, sizeof(bands));
        samples(qmf, sizeof(qmf));
        dsp.hybrid_synthesis_deint(qmf, bands, starts[test], lengths[test]);
        record("deinterleave", test, qmf, sizeof(qmf));
    }

    const int counts[] = {0, 1, 4, 8, 12}, strides[] = {1, 32, -2, 0};
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 4; ++j) {
            int n = counts[i], stride = strides[j];
            _Alignas(32) float src[13][2], filter[12][8][2], out[355][2];
            int start = stride < 0 && n ? (n - 1) * -stride : 0;
            samples(src, sizeof(src)); samples(filter, sizeof(filter)); samples(out, sizeof(out));
            dsp.hybrid_analysis(out + 1 + start, src, filter, stride, n);
            record("filter", i * 4 + j, out, sizeof(out));
        }
    }
    return ferror(stdout);
}
