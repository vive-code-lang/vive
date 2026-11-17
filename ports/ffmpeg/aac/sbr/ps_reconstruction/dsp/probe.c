/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacpsdsp.h"
#include "libavutil/cpu.h"

static uint32_t seed = 0x9ab127b3;

static INTFLOAT sample(int fraction)
{
    seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
    int32_t value = (int)(seed >> 12) - (1 << 19);
#if USE_FIXED
    return value * (1 << (fraction - 20));
#else
    (void)fraction;
#ifdef PS_IEEE_EDGES
    if ((seed & 7) <= 2) {
        static const uint32_t edge[] = {
            0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000,
            0x807fffff, 0x80800000, 0x7f7fffff, 0xff7fffff,
            0x7f800000, 0xff800000, 0x7fc12345, 0xffc25555, 0x7fa11112, 0xffa22222
        };
        float sample;
        uint32_t bits = edge[(seed >> 16) & 15];
        memcpy(&sample, &bits, sizeof(sample));
        return sample;
    }
#endif
    return (float)value * (1.f / (1 << 20));
#endif
}

static void fill(void *buf, size_t size, int fraction)
{
    INTFLOAT *p = buf;
    for (size_t i = 0; i < size / sizeof(*p); ++i)
        p[i] = sample(fraction);
}

static void emit(const char *name, int index, const void *data, size_t size)
{
    printf("%s %d %zu\n", name, index, size);
    if (fwrite(data, 1, size, stdout) != size)
        exit(1);
}

int main(int argc, char **argv)
{
    PSDSPContext dsp;
    int aligned_rows = 0, full_analysis = 0, full_synthesis = 0;
    av_force_cpu_flags(0);
    AAC_RENAME(ff_psdsp_init)(&dsp);
    if (argc > 1) {
        PSDSPContext portable = dsp;
        av_force_cpu_flags(!strcmp(argv[1], "auto") ? -1 : (int)strtol(argv[1], NULL, 0));
        AAC_RENAME(ff_psdsp_init)(&dsp);
        uint8_t selected[] = {
            dsp.add_squares != portable.add_squares,
            dsp.mul_pair_single != portable.mul_pair_single,
            dsp.hybrid_analysis != portable.hybrid_analysis,
            dsp.hybrid_analysis_ileave != portable.hybrid_analysis_ileave,
            dsp.hybrid_synthesis_deint != portable.hybrid_synthesis_deint,
            dsp.decorrelate != portable.decorrelate,
            dsp.stereo_interpolate[0] != portable.stereo_interpolate[0],
            dsp.stereo_interpolate[1] != portable.stereo_interpolate[1]
        };
        emit("selection", 0, selected, sizeof(selected));
        aligned_rows = (ARCH_ARM || ARCH_X86) && (selected[0] || selected[1]);
        full_analysis = selected[3];
        full_synthesis = selected[4];
    }
    const int lens[] = {0, 1, 2, 7, 13, 31, 32};
    const int starts[] = {64, 63, 3, 5, 0, 3, 5};
    for (int test = 0; test < 7; ++test) {
        int n = lens[test];
        if (argc > 1 && !n)
            continue;
        _Alignas(32) INTFLOAT src[34][2], dst[34][2], gain[34], mag[34];
        fill(src, sizeof(src), 27);
        fill(mag, sizeof(mag), 27);
        fill(dst, sizeof(dst), 25);
        fill(gain, sizeof(gain), 20);
        /* ARMv7 NEON and x86 SIMD use aligned power and gain loads. */
        int lead = aligned_rows ? 0 : 1;
        dsp.add_squares(mag + lead, src + lead, n);
        dsp.mul_pair_single(dst + lead, src + lead, gain + lead, n);
        emit("energy", n, mag, sizeof(mag));
        emit("scale", n, dst, sizeof(dst));

        _Alignas(32) INTFLOAT qmf[2][38][64], bands[64][32][2];
        fill(qmf, sizeof(qmf), 28);
        fill(bands, sizeof(bands), 26);
        /* The installed planar kernels receive one complete QMF frame.
         * The scalar workers also accept partial rows at arbitrary bands. */
        int qmf_band = test & 1 ? 3 : 5;
        dsp.hybrid_analysis_ileave(bands, qmf, full_analysis ? qmf_band : starts[test],
                                  full_analysis ? PS_QMF_TIME_SLOTS : n);
        emit("interleave", n, bands, sizeof(bands));
        fill(qmf, sizeof(qmf), 28);
        dsp.hybrid_synthesis_deint(qmf, bands, full_synthesis ? qmf_band : starts[test],
                                   full_synthesis ? PS_QMF_TIME_SLOTS : n);
        emit("deinterleave", n, qmf, sizeof(qmf));

        _Alignas(32) INTFLOAT hist[3][37][2], phase[3][2], phi[2];
        fill(hist, sizeof(hist), 27);
        fill(phase, sizeof(phase), 30);
        fill(phi, sizeof(phi), 30);
        INTFLOAT slope = sample(30);
        for (int pass = 0; pass < 2; ++pass) {
            dsp.decorrelate(dst + 1, src + 1, hist, phi, phase, gain + 1, slope, n);
            emit("decorrelate", 2 * n + pass, dst, sizeof(dst));
            emit("history", 2 * n + pass, hist, sizeof(hist));
        }
        _Alignas(32) INTFLOAT left[34][2], right[34][2], h[2][4], step[2][4];
        fill(left, sizeof(left), 27);
        fill(right, sizeof(right), 27);
        fill(h, sizeof(h), 28);
        fill(step, sizeof(step), 20);
        for (int phase_mix = 0; phase_mix < 2; ++phase_mix) {
            dsp.stereo_interpolate[phase_mix](left + 1, right + 1, h, step, n);
            emit("left", 2 * n + phase_mix, left, sizeof(left));
            emit("right", 2 * n + phase_mix, right, sizeof(right));
        }
    }
    const int strides[] = {1, 32, -2, 0};
    const int widths[] = {0, 1, 4, 8, 12};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 5; ++j) {
            _Alignas(32) INTFLOAT in[13][2], filter[12][8][2], out[354][2];
            int n = widths[j], stride = strides[i];
            if (argc > 1 && (!n || !stride))
                continue;
            int first = stride < 0 && n ? (n - 1) * -stride : 0;
            fill(in, sizeof(in), 27);
            fill(filter, sizeof(filter), 31);
            fill(out, sizeof(out), 27);
            dsp.hybrid_analysis(out + first + 1, in, filter, stride, n);
            emit("filter", 5 * i + j, out, sizeof(out));
        }
    }
    return ferror(stdout);
}
