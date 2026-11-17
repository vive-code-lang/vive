/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libswresample/resample.h"
#include "../vive_swr.h"

/* Compare with the scalar DSP selected by the stock binary, including the
 * rounding precision of interpolation, its flags and fractional clock. */
static unsigned check(int format, unsigned taps, int linear, int exceptions)
{
    enum { frames = 7, phases = 3, stride = 48, input = 72 };
    union { double d[256]; float f[512]; uint8_t b[2048]; } samples, bank, expected, actual;
    const unsigned unit = format == AV_SAMPLE_FMT_FLTP ? 4 : 8;
    for (unsigned i = 0; i < input; ++i) {
        double x = (double)((int)((i * 81761U) % 8191) - 4095) / 1021;
        if (unit == 4) samples.f[i] = (float)x;
        else samples.d[i] = x;
    }
    for (unsigned i = 0; i < (phases + 1) * stride; ++i) {
        double x = (double)((int)((i * 313U) % 127) - 63) / 179;
        if (unit == 4) bank.f[i] = (float)x;
        else bank.d[i] = x;
    }
    if (exceptions) {
        /* Signals become quiet as soon as the tap participates in arithmetic. */
        if (unit == 4) {
            const uint32_t values[] = {0x80000000, 1, 0x7f800001, 0xff800000};
            memcpy(samples.f + 3, values, sizeof(values));
        } else {
            const uint64_t values[] = {UINT64_C(0x8000000000000000), 1,
                                       UINT64_C(0x7ff0000000000001), UINT64_C(0xfff0000000000000)};
            memcpy(samples.d + 3, values, sizeof(values));
        }
    }
    ResampleContext c = {.filter_bank = bank.b, .filter_length = taps, .filter_alloc = stride,
                         .phase_count = phases, .index = 2, .frac = 7, .src_incr = 101,
                         .dst_incr_div = 5, .dst_incr_mod = 39, .format = format};
    swri_resample_dsp_init(&c);
    memset(&actual, 0xa5, sizeof(actual));
    memset(&expected, 0xa5, sizeof(expected));
    feclearexcept(FE_ALL_EXCEPT);
    int consumed = (linear ? c.dsp.resample_linear : c.dsp.resample_common)
                    (&c, expected.b, samples.b, frames, 1);
    const int flags = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    uint64_t used, phase, frac;
    int ok = vive_swr_fir_float(samples.b, input * unit, bank.b, (phases + 1) * stride * unit,
                                actual.b, frames * unit, frames, taps, stride, phases,
                                2, 7, 101, 5, 39, linear, HAVE_BIGENDIAN, unit, 0, 0,
                                &used, &phase, &frac);
    const int got_flags = fetestexcept(FE_ALL_EXCEPT);
    if (ok && consumed == used && c.index == phase && c.frac == frac && got_flags == flags &&
        !memcmp(expected.b, actual.b, sizeof(actual)))
        return 0;
    unsigned i = 0;
    while (i < frames * unit && expected.b[i] == actual.b[i]) ++i;
    fprintf(stderr, "format=%d taps=%u linear=%d special=%d mode=%x flags=%x/%x "
                    "ok=%d consumed=%d/%"PRIu64" phase=%d/%"PRIu64" frac=%d/%"PRIu64
                    " byte=%u/%u\n", format, taps, linear, exceptions, fegetround(), flags, got_flags,
            ok, consumed, used, c.index, phase, c.frac, frac, i, frames * unit);
    return 1;
}

/* The last x86 vector may extend past the logical tap. Refusing that short
 * source must preserve the first output too, even though its row fits. */
static int padded_tail(void)
{
    const float input[4] = { 1, 2, 3, 4 }, bank[8] = { 1 };
    float output[2] = { -4, -3 };
    uint64_t used = 19, phase = 23, frac = 29;
    bool ok = vive_swr_fir_float((const uint8_t *)input, sizeof(input),
                                 (const uint8_t *)bank, sizeof(bank),
                                 (uint8_t *)output, sizeof(output),
                                 2, 1, 8, 1, 0, 0, 1, 1, 0, 0, HAVE_BIGENDIAN, 4, 1, 3,
                                 &used, &phase, &frac);
    return !ok && output[0] == -4 && output[1] == -3 && used == 19 && phase == 23 && frac == 29;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int formats[] = { AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_DBLP };
    const unsigned lengths[] = { 1, 2, 3, 4, 7, 8, 12, 15, 16, 17, 22, 31, 32, 33, 38, 48 };
    unsigned count = 0, failed = 0;
    av_force_cpu_flags(0);
    for (unsigned m = 0; m < 4; ++m) {
        if (fesetround(modes[m])) return 2;
        for (unsigned f = 0; f < 2; ++f)
            for (unsigned i = 0; i < sizeof(lengths) / sizeof(lengths[0]); ++i)
                for (int linear = 0; linear <= 1; ++linear)
                    for (int specials = 0; specials <= 1; ++specials) {
                        failed += check(formats[f], lengths[i], linear, specials);
                        ++count;
                    }
    }
    printf("%u raw scalar FIR comparisons, %u mismatches\n", count, failed);
    if (!padded_tail()) {
        fputs("a short SIMD-padded input changed a completed output\n", stderr);
        return 1;
    }
    return failed != 0;
}
