/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/sbrdsp.h"
#include "libavutil/cpu.h"
#include "libavutil/riscv/cpu.h"

typedef float Complex[2];
static uint32_t seed = 0x6427bc39U;
static int ieee;

static void samples(void *out, size_t size)
{
    static const uint32_t edges[] = {
        0x7fc12345, 0xffc91def, 0x7fa11111, 0, 0x80000000,
        0x7f800000, 0xff800000, 1, 0x807fffff, 0x7f7fffff,
    };
    uint8_t *data = out;
    for (size_t pos = 0; pos < size; pos += sizeof(float)) {
        seed = seed * 1664525U + 1013904223U;
        uint32_t bits = (seed & 0x807fffffU) | ((115U + (seed >> 24) % 21) << 23);
        if (ieee && (seed & 7) < 2)
            bits = edges[(seed >> 8) % (sizeof(edges) / sizeof(*edges))];
        memcpy(data + pos, &bits, sizeof(bits));
    }
}

static void emit(const char *name, int index, const void *buffer, size_t size)
{
    printf("%s %d %zu\n", name, index, size);
    if (fwrite(buffer, 1, size, stdout) != size)
        exit(1);
}

static void rounding_mode(unsigned mode)
{
    __asm__ volatile("csrw frm,%0\n\tcsrw fflags,zero" :: "r"(mode) : "memory");
}

static unsigned exceptions(void)
{
    unsigned value;
    __asm__ volatile("csrr %0,fflags" : "=r"(value) :: "memory");
    return value;
}

static uint32_t word(float value)
{
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static float from_word(uint32_t bits)
{
    float value;
    memcpy(&value, &bits, sizeof(value));
    return value;
}

static void floating_environment(SBRDSPContext *d, const uint8_t *selected)
{
    /* A discarded multiply in a harmonic lane can still raise NX, UF or NV.
     * The output samples alone cannot distinguish it from an omitted multiply. */
    static const uint32_t gains[] = {
        0, 0x3f800000, 0x3e99999a, 1, 0x7fc11111, 0x7fa12345, 0x7f800000
    };
    static const uint32_t bandwidths[] = {
        0x3f800000, 0x3e99999a, 1, 0x7fa12345, 0x7f7fffff
    };
    uint8_t noise_flags[4][5][7], empty_flags[5][9];
    uint32_t noise_tie[5][2], gain_tie[5][2], hf_tie[5][2];
    unsigned saved;
    __asm__ volatile("csrr %0,fcsr" : "=r"(saved) :: "memory");
    for (unsigned mode = 0; mode < 5; ++mode) {
        Complex x[12] = {{0}}, y[12] = {{0}};
        if (selected[5]) {
            float s[4] = {1, 1, 1, 1}, g[4];
            for (int p = 0; p < 4; ++p) {
                for (int q = 0; q < 7; ++q) {
                    memset(y, 0, sizeof(y));
                    for (int i = 0; i < 4; ++i)
                        g[i] = from_word(gains[q]);
                    rounding_mode(mode);
                    d->hf_apply_noise[p](y, s, g, 4, 1, 4);
                    noise_flags[p][mode][q] = exceptions();
                }
            }
            /* Add half an ulp of the first noise coefficient. Pick the
             * direction that separates ties-away from ties-to-even. */
            uint32_t c = word(ff_sbr_noise_table[1][0]);
            uint32_t sign = c ^ ((c & 1) << 31);
            y[0][0] = from_word((sign & 0x80000000) | ((((c >> 23) & 255) - 24) << 23));
            y[0][1] = 0;
            s[0] = 0;
            g[0] = 1;
            rounding_mode(mode);
            d->hf_apply_noise[0](y, s, g, 0, 0, 1);
            noise_tie[mode][1] = exceptions();
            noise_tie[mode][0] = word(y[0][0]);
        }
        if (selected[3]) {
            for (int k = 0; k < 9; ++k) {
                float a[2] = {1, 1}, b[2] = {1, 1};
                float bw = k < 5 ? from_word(bandwidths[k]) : 1.5f;
                if (k >= 5)
                    (k < 7 ? a : b)[(k - 5) & 1] = from_word(0x3f800001);
                rounding_mode(mode);
                d->hf_gen(y + 2, (const Complex *)x + 2, a, b, bw, 2, 2);
                empty_flags[mode][k] = exceptions();
            }
            float a[2] = {1, 0}, b[2] = {0, 0};
            x[3][0] = from_word(0x33800000); /* 2^-24 */
            x[4][0] = 1;
            rounding_mode(mode);
            d->hf_gen(y + 2, (const Complex *)x + 2, a, b, 1, 2, 3);
            hf_tie[mode][1] = exceptions();
            hf_tie[mode][0] = word(y[4][0]);
        }
        if (selected[4]) {
            Complex high[1][40] = {{{0}}};
            float gain = 1.5f;
            high[0][0][0] = from_word(0x3f800003); /* 1 + 3*2^-23 */
            rounding_mode(mode);
            d->hf_g_filt(y, (const Complex (*)[40])high, &gain, 1, 0);
            gain_tie[mode][1] = exceptions();
            gain_tie[mode][0] = word(y[0][0]);
        }
    }
    __asm__ volatile("csrw fcsr,%0" :: "r"(saved) : "memory");
    if (selected[5]) {
        for (int p = 0; p < 4; ++p)
            emit("noise-flags", p, noise_flags[p], sizeof(noise_flags[p]));
        emit("noise-rounding", 0, noise_tie, sizeof(noise_tie));
    }
    if (selected[3]) {
        emit("prediction-empty-flags", 0, empty_flags, sizeof(empty_flags));
        emit("prediction-rounding", 0, hf_tie, sizeof(hf_tie));
    }
    if (selected[4])
        emit("gain-rounding", 0, gain_tie, sizeof(gain_tie));
}

int main(int argc, char **argv)
{
    SBRDSPContext scalar, dsp;
    if (argc != 3)
        return 1;
    int flags = !strcmp(argv[1], "auto") ? av_get_cpu_flags() : atoi(argv[1]);
    ieee = atoi(argv[2]);
    av_force_cpu_flags(0);
    ff_sbrdsp_init(&scalar);
    av_force_cpu_flags(flags);
    ff_sbrdsp_init(&dsp);
#define SELECTED(field) (scalar.field != dsp.field)
    const uint8_t selection[] = {
        SELECTED(sum64x5), SELECTED(sum_square), SELECTED(autocorrelate),
        SELECTED(hf_gen), SELECTED(hf_g_filt),
        SELECTED(hf_apply_noise[0]), SELECTED(hf_apply_noise[1]),
        SELECTED(hf_apply_noise[2]), SELECTED(hf_apply_noise[3]),
        SELECTED(neg_odd_64), SELECTED(qmf_pre_shuffle), SELECTED(qmf_post_shuffle),
        SELECTED(qmf_deint_neg), SELECTED(qmf_deint_bfly),
    };
    emit("selection", flags, selection, sizeof(selection));

    /* The scalar sum walks pairs of complex samples. These even counts straddle
     * the LMUL=8 strip boundary for VLEN=128, 256, 512 and 1024. */
    static const int lengths[] = {0, 2, 14, 16, 18, 30, 32, 34, 62, 64, 66, 126, 128, 130, 258};
    for (unsigned i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
        Complex x[258];
        samples(x, sizeof(x));
        float result = dsp.sum_square(x, lengths[i]);
        emit("squares", lengths[i], &result, sizeof(result));

        float corr[3][2][2];
        memset(corr, 0xa7, sizeof(corr));
        dsp.autocorrelate((const Complex *)x, corr);
        emit("covariance", i, corr, sizeof(corr));

        float bands[322];
        samples(bands, sizeof(bands));
        dsp.sum64x5(bands + 1);
        emit("bands", i, bands, sizeof(bands));

        /* A vector strip can be shorter than the preceding strip. Every
         * accumulated lane still contributes to the final sum of squares. */
        for (int k = 0; k < lengths[i]; ++k) {
            x[k][0] = 1.f;
            x[k][1] = 0.f;
        }
        result = dsp.sum_square(x, lengths[i]);
        emit("unit-squares", lengths[i], &result, sizeof(result));
    }

    if (selection[1]) {
        /* Leave a single +1 in the last lane of strip one. The short final
         * strip must not make that lane disappear during horizontal reduction. */
        size_t lanes = ff_get_rv_vlenb() * 2; /* e32, m8 */
        Complex *sparse = calloc(lanes + 1, sizeof(*sparse));
        if (!sparse)
            return 1;
        sparse[(lanes - 1) / 2][(lanes - 1) % 2] = 1;
        float result = dsp.sum_square(sparse, lanes + 1);
        emit("last-live-lane", (int)lanes, &result, sizeof(result));
        free(sparse);
    }

    static const int counts[] = {0, 1, 2, 7, 15, 16, 17, 27, 31, 32, 33, 37, 40, 63, 64};
    for (unsigned i = 0; i < sizeof(counts) / sizeof(*counts); ++i) {
        Complex input[44], output[70], original[70], high[64][40];
        float a[2], b[2], bw, tone[64], gain[64];
        int count = counts[i];
        samples(input, sizeof(input)); samples(original, sizeof(original));
        samples(high, sizeof(high)); samples(a, sizeof(a));
        samples(b, sizeof(b)); samples(&bw, sizeof(bw));
        samples(tone, sizeof(tone)); samples(gain, sizeof(gain));
        for (int k = 0; k < 64; ++k) {
            if (k % 3 == 0) tone[k] = 0.f;
            if (k % 3 == 1) tone[k] = -0.f;
        }

        int start = 2 + i % 4, end = start + (count > 37 ? 37 : count);
        memcpy(output, original, sizeof(output));
        dsp.hf_gen(output, (const Complex *)input, a, b, bw, start, end);
        emit("prediction", i, output, sizeof(output));

        memcpy(output, original, sizeof(output));
        dsp.hf_g_filt(output + 1, (const Complex (*)[40])high, gain, count, (13*i) % 40);
        emit("gain", i, output, sizeof(output));

        for (int phase = 0; phase < 4; ++phase) {
            memcpy(output, original, sizeof(output));
            /* Cross the end of the 512-entry noise cycle inside a strip and
             * between strips, with alternating odd- and even-phase signs. */
            const int first[] = {0, 479, 499, 509, 510, 511};
            dsp.hf_apply_noise[phase](output + 1, tone, gain, first[i % 6], i & 1, count);
            emit("noise", i*4 + phase, output, sizeof(output));
        }
    }
    if (ieee && (selection[3] || selection[4] || selection[5]))
        floating_environment(&dsp, selection);
    return ferror(stdout);
}
