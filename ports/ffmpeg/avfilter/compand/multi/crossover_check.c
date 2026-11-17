/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "multi.h"

/* Build with the pinned stock FFmpeg tree so its two private crossover
 * functions serve as the independent reference. */
#define ff_af_mcompand reference_af_mcompand
#include "libavfilter/af_mcompand.c"

static uint64_t bits(double d)
{
    uint64_t v;
    memcpy(&v, &d, sizeof(v));
    return v;
}

static int equal(const char *field, int index, uint64_t expected, uint64_t actual)
{
    if (expected == actual)
        return 1;
    fprintf(stderr, "%s[%d] stock=%016" PRIx64 " checked=%016" PRIx64 "\n",
            field, index, expected, actual);
    return 0;
}

/* Use the same unknown planes as the registered AVFrame callback. Inlining
 * the reference into a test with local arrays can fuse both channels into a
 * vector with different round-toward-infinity intermediates. */
void stock_crossover(int, Crossover *, double *, double *, double *, size_t);
av_noinline void stock_crossover(int ch, Crossover *state, double *in,
                                 double *low, double *high, size_t count)
{
    crossover(ch, state, in, low, high, count);
}

static int frames(Crossover *ref, const uint8_t *coefs, int big, int kind)
{
    static const int lengths[] = { 0, 1, 3, 4, 5, 11, 1, 37, 17 };
    static const uint64_t special[] = {
        UINT64_C(0x7ff8000000004219), UINT64_C(0xfff8000000004219),
        UINT64_C(0x7ff0000000004219), UINT64_C(0x7ff0000000000000),
        UINT64_C(0x0000000000000001)
    };
    uint8_t history[192], in[37*8], low[37*8], high[37*8];
    double inputs[37], lows[37], highs[37];
    uint64_t pos = ref->pos = 2;
    int sample = 0;
    for (int j = 0; j < 24; ++j) {
        double v = ((j % 12) - 6) * 0.125;
        memcpy((uint8_t *)ref->previous + j*8, &v, 8);
        AV_WL64(history + j*8, bits(v));
    }
    for (size_t block = 0; block < FF_ARRAY_ELEMS(lengths); ++block) {
        int n = lengths[block];
        for (int i = 0; i < n; ++i, ++sample) {
            uint64_t word = bits((((sample * 1553) % 9397) - 4522) * 0.0001220703125);
            static const uint64_t mixed[] = {
                UINT64_C(0x3ff0000000000000), UINT64_C(0x7ff0000000000134),
                UINT64_C(0xbfae000000000000), UINT64_C(0xfff8000000000025),
                UINT64_C(0x7ff80000000000da), UINT64_C(0xfff0000000000171),
                1, UINT64_C(0xfff0000000000000), UINT64_C(0x8000000000000000)
            };
            if (kind == 6)
                word = mixed[sample * 5 % FF_ARRAY_ELEMS(mixed)];
            else if (sample == 8 && kind)
                word = special[kind - 1];
            memcpy(inputs + i, &word, 8);
            if (big) AV_WB64(in + 8*i, word); else AV_WL64(in + 8*i, word);
        }
        stock_crossover(0, ref, inputs, lows, highs, n);
        if (!vive_mcompand_crossover(in, n*8, low, n*8, high, n*8, coefs, 120,
                                    history, sizeof(history), pos, n, big, &pos) ||
            !equal("position", (int)block, ref->pos, pos))
            return 0;
        for (int i = 0; i < n; ++i)
            if (!equal("low", i, bits(lows[i]), big ? AV_RB64(low + 8*i) : AV_RL64(low + 8*i)) ||
                !equal("high", i, bits(highs[i]), big ? AV_RB64(high + 8*i) : AV_RL64(high + 8*i)))
                return 0;
        for (int j = 0; j < 24; ++j) {
            uint64_t reference;
            memcpy(&reference, (const uint8_t *)ref->previous + 8*j, 8);
            if (!equal("history", j, reference, AV_RL64(history + j*8)))
                return 0;
        }
    }
    return 1;
}

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    static const int rates[] = { 44100, 48000 };
    static const double frequencies[] = { -13, 0, 0.125, 97, 1200.3, 10700.7, 22050, 24000, 24001 };
    int checks = 0, streams = 0;
    for (size_t m = 0; m < FF_ARRAY_ELEMS(modes); ++m) {
        if (fesetround(modes[m]))
            return 1;
        for (size_t r = 0; r < FF_ARRAY_ELEMS(rates); ++r) {
            for (size_t f = 0; f < FF_ARRAY_ELEMS(frequencies); ++f) {
                int rate = rates[r];
                double hz = frequencies[f];
                AVFilterLink link = { .sample_rate = rate, .ch_layout.nb_channels = 1 };
                Crossover ref = {0};
                uint8_t coefs[120];
                uint64_t status;
                memset(ref.coefs, 0x23, sizeof(ref.coefs));
                memset(coefs, 0x23, sizeof(coefs));
                int result = crossover_setup(&link, &ref, hz);
                if (!vive_mcompand_coefficients(coefs, sizeof(coefs), bits(hz), rate, &status) ||
                    !equal("status", 0, -(int64_t)result, status))
                    return 1;
                for (int j = 0; j < 15; ++j) {
                    if (!equal("coefs", j, bits(ref.coefs[j]), AV_RL64(coefs + 8*j))) {
                        fprintf(stderr, "round=%d rate=%d Hz=%g\n", modes[m], rate, hz);
                        return 1;
                    }
                }
                ++checks;
                if (result < 0)
                    continue;
                for (int big = 0; big <= 1; ++big)
                    for (int kind = 0; kind < 7; ++kind) {
                        if (!frames(&ref, coefs, big, kind)) {
                            fprintf(stderr, "round=%d rate=%d Hz=%g big=%d signal=%d\n",
                                    modes[m], rate, hz, big, kind);
                            return 1;
                        }
                        ++streams;
                    }
                av_free(ref.previous);
            }
        }
    }
    printf("mcompand crossover: %d coefficient/status profiles, %d split streams, both byte orders, 4 rounding modes\n",
           checks, streams);
    return 0;
}
