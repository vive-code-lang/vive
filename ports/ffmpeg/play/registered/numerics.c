/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Original FFplay formulas, exercised against the registered Surface ABI. */
#include "vive_ffplay_playback.h"
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

static uint64_t bits64(double x)
{
    uint64_t bits;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static uint32_t bits32(float x)
{
    uint32_t bits;
    memcpy(&bits, &x, sizeof(bits));
    return bits;
}

static void store32(uint8_t *p, uint32_t word, int big)
{
    for (int n = 0; n < 4; ++n)
        p[n] = word >> (8 * (big ? 3 - n : n));
}

static uint32_t original_pixel(const float *left, const float *right, int nfreq, int channels)
{
    double w = 1 / sqrt(nfreq);
    int a = sqrt(w * sqrt(left[0] * left[0] + left[1] * left[1]));
    int b = channels == 2 ? sqrt(w * hypot(right[0], right[1])) : a;
    a = a < 255 ? a : 255;
    b = b < 255 ? b : 255;
    return (a << 16) + (b << 8) + ((a + b) >> 1);
}

static void spectrum(int mode, unsigned *columns)
{
    enum { rows = 31, pitch = 20, span = (rows - 1) * pitch + 4 };
    uint8_t left[rows * 8], right[rows * 8], expect[span + 8], got[span + 8];
    const int nfreq[] = { 32, 64, 127, 1024 };
    for (unsigned f = 0; f < sizeof(nfreq) / sizeof(nfreq[0]); ++f)
        for (int channels = 1; channels <= 2; ++channels)
            for (int big = 0; big <= 1; ++big)
                for (int reverse = 0; reverse <= 1; ++reverse) {
                    int stride = reverse ? -pitch : pitch;
                    int first = reverse ? span - 4 : 0;
                    memset(expect, 0x9d, sizeof(expect));
                    memset(got, 0x9d, sizeof(got));
                    for (int row = 0; row < rows; ++row) {
                        unsigned level = (row * 37) % 271;
                        float edge = (float)(level * level * sqrt(nfreq[f]));
                        float l[] = { nextafterf(edge, row % 2 ? INFINITY : 0.0f),
                                      row % 3 ? (float)(row - 17) : -0.0f };
                        float r[] = { row % 2 ? -edge : 0.0f, edge * (float)(row % 7) / 5.0f };
                        for (int c = 0; c < 2; ++c) {
                            store32(left + row * 8 + c * 4, bits32(l[c]), big);
                            store32(right + row * 8 + c * 4, bits32(r[c]), big);
                        }
                        store32(expect + 4 + first + row * stride, original_pixel(l, r, nfreq[f], channels), big);
                    }
                    assert(vive_play_spectrum_column(left, sizeof(left), right, sizeof(right),
                                                     got + 4, span, rows, first, (uint64_t)(int64_t)stride,
                                                     nfreq[f], channels, big));
                    if (memcmp(expect, got, sizeof(expect))) {
                        fprintf(stderr, "spectrum mode=%d frequencies=%d channels=%d big=%d reverse=%d\n",
                                mode, nfreq[f], channels, big, reverse);
                        assert(0);
                    }
                    ++*columns;
                }
}

static void subtitle(unsigned *clocks)
{
    const double starts[] = { -0.0, 0.125, -84172.375, 0x1p48 };
    const uint32_t times[] = { 0, 1, 12345, 16777217, UINT32_MAX };
    for (unsigned i = 0; i < sizeof(starts) / sizeof(starts[0]); ++i)
        for (unsigned j = 0; j < sizeof(times) / sizeof(times[0]); ++j) {
            double end = starts[i] + (float)times[j] / 1000;
            double now[] = { nextafter(end, -INFINITY), end, nextafter(end, INFINITY), NAN };
            for (unsigned k = 0; k < sizeof(now) / sizeof(now[0]); ++k) {
                uint64_t visible, expired, stale;
                assert(vive_play_subtitle_visible(bits64(now[k]), bits64(starts[i]), times[j], &visible));
                assert(vive_play_subtitle_expired(7, 7, bits64(now[k]), bits64(starts[i]), times[j],
                                                  0, 0, 0, &expired));
                assert(vive_play_subtitle_expired(6, 7, bits64(now[k]), bits64(starts[i]), times[j],
                                                  0, 0, 0, &stale));
                assert(visible == (now[k] >= end) && expired == (now[k] > end) && stale == 1);
                ++*clocks;
            }
        }
}

static int64_t filter_time;
static double previous_clock, filter_delay;
static unsigned writes;

bool vive_ffplay_pump_ticks(uint64_t *time)
{
    *time = (uint64_t)filter_time;
    return true;
}

bool vive_ffplay_pump_previous_clock(uint64_t pump, uint64_t *value)
{
    *value = bits64(previous_clock);
    return true;
}

bool vive_ffplay_pump_write_delay(uint64_t pump, uint64_t value)
{
    memcpy(&filter_delay, &value, sizeof(filter_delay));
    ++writes;
    return true;
}

static unsigned filter_clock(void)
{
    static const int64_t times[] = { 0, 8912345, INT64_C(9007199254740995) };
    unsigned cases = 0;
    for (unsigned i = 0; i < sizeof(times) / sizeof(times[0]); i++) {
        filter_time = times[i];
        double now = (double)filter_time / 1000000.0;
        const double prior[] = { now, now + 1.0, now - 1.0, nextafter(now - 1.0, -INFINITY),
                                 nextafter(now + 1.0, INFINITY), now - 10.0 };
        for (unsigned j = 0; j < sizeof(prior) / sizeof(prior[0]); j++) {
            previous_clock = prior[j];
            double measured = now - previous_clock;
            writes = 0;
            assert(vive_play_pump_delay(0));
            assert(writes == 1u + (fabs(measured) > 1.0));
            assert(bits64(filter_delay) == bits64(fabs(measured) > 1.0 ? 0.0 : measured));
            ++cases;
        }
    }
    return cases;
}

int main(void)
{
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    unsigned columns = 0, clocks = 0, filters = 0;
    for (unsigned i = 0; i < sizeof(modes) / sizeof(modes[0]); ++i) {
        assert(fesetround(modes[i]) == 0);
        spectrum(modes[i], &columns);
        subtitle(&clocks);
        filters += filter_clock();
    }
    printf("%u spectrum columns, %u subtitle boundaries, %u filter deadlines\n", columns, clocks, filters);
    return 0;
}
