/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/rv34dsp.h"
#include "rv40_dsp_adapter.h"

enum { EXTENT = 2048 };
typedef struct Planes {
    uint8_t a[EXTENT], b[EXTENT], before[EXTENT], expected[EXTENT], actual[EXTENT];
} Planes;

static uint32_t random_word(void)
{
    static uint32_t state = 40391;
    state = state * 1664525U + 1013904223U;
    return state;
}

static void fill(Planes *p, unsigned pattern, int pitch)
{
    for (size_t at = 0; at < EXTENT; ++at) {
        unsigned a = random_word() >> 24;
        switch (pattern % 8) {
        case 0: a = 0; break;
        case 1: a = 255; break;
        case 2: a = ((at / pitch) ^ (at % pitch)) & 1 ? 255 : 0; break;
        case 3: a = (at % pitch) % 5 == 2 ? 255 : 0; break;
        case 4: a = (at / pitch) % 5 == 2 ? 255 : 0; break;
        }
        p->a[at] = a;
        p->b[at] = random_word() >> 24;
        p->before[at] = random_word() >> 24;
    }
}

static void reset(Planes *p)
{
    memcpy(p->expected, p->before, EXTENT);
    memcpy(p->actual, p->before, EXTENT);
}

static int check_edges(const RV34DSPContext *stock, const RV34DSPContext *checked)
{
    uint8_t reference[EXTENT], a[EXTENT], b[EXTENT];
    unsigned strong_edges = 0, weak_changes = 0, strong_changes = 0;
    for (int i = 0; i < 8192; ++i) {
        int pitch = 20 + i % 13, stride = (i & 1) ? -pitch : pitch;
        int origin = 12 * pitch + 7, dir = (i >> 1) & 1;
        unsigned base = 32 + random_word() % 190;
        for (int j = 0; j < EXTENT; ++j) {
            unsigned v = random_word() >> 24;
            reference[j] = (i & 4) ? v : base + v % 13;
        }
        int alpha = (random_word() >> 16) % 160, beta = (random_word() >> 16) % 65;
        int beta2 = (random_word() >> 16) % 180, lim = (random_word() >> 16) % 24;
        int lq = (random_word() >> 16) % 15, lp = (random_word() >> 16) % 15;
        int edge = (i >> 3) & 1, p, q, cp, cq;
        int st = stock->rv40_loop_filter_strength[dir](reference + origin, stride, beta, beta2, edge, &p, &q);
        int ct = checked->rv40_loop_filter_strength[dir](reference + origin, stride, beta, beta2, edge, &cp, &cq);
        if (st != ct || p != cp || q != cq) {
            fprintf(stderr, "strength mismatch case %d (%d %d %d and %d %d %d)\n", i, st, p, q, ct, cp, cq);
            return 1;
        }
        strong_edges += st;
        p = (i >> 4) & 1; q = (i >> 5) & 1;
        memcpy(a, reference, sizeof(a)); memcpy(b, reference, sizeof(b));
        stock->rv40_weak_loop_filter[dir](a + origin, stride, p, q, alpha, beta, lim, lq, lp);
        checked->rv40_weak_loop_filter[dir](b + origin, stride, p, q, alpha, beta, lim, lq, lp);
        if (memcmp(a, b, sizeof(a))) {
            fprintf(stderr, "weak edge mismatch case %d\n", i);
            return 1;
        }
        weak_changes += memcmp(a, reference, sizeof(a)) != 0;
        memcpy(a, reference, sizeof(a)); memcpy(b, reference, sizeof(b));
        int dither = i % 13, chroma = (i >> 6) & 1;
        stock->rv40_strong_loop_filter[dir](a + origin, stride, alpha, lim, dither, chroma);
        checked->rv40_strong_loop_filter[dir](b + origin, stride, alpha, lim, dither, chroma);
        if (memcmp(a, b, sizeof(a))) {
            fprintf(stderr, "strong edge mismatch case %d dither %d\n", i, dither);
            return 1;
        }
        strong_changes += memcmp(a, reference, sizeof(a)) != 0;
    }
    printf("24576 deblock comparisons matched stock (%u strong decisions, %u weak and %u strong writes)\n",
           strong_edges, weak_changes, strong_changes);
    return 0;
}

int main(void)
{
    static const int heights[] = { 1, 3, 4, 8, 13 };
    RV34DSPContext oracle = { 0 }, candidate = { 0 };
    Planes p;
    unsigned luma = 0, chroma = 0, weights = 0;
    av_force_cpu_flags(0);
    ff_rv40dsp_init(&oracle);
    rv40_install_mc(&candidate);
    rv40_install_filter(&candidate);
    for (int trial = 0; trial < 64; ++trial) {
        int pitch = 24 + 4 * (trial % 5), stride = trial & 1 ? -pitch : pitch;
        int origin = (stride < 0 ? 24 : 4) * pitch + 4;
        fill(&p, trial, pitch);
        for (int slot = 0; slot < 2; ++slot) {
            for (int avg = 0; avg < 2; ++avg) {
                qpel_mc_func *lref = avg ? oracle.avg_pixels_tab[slot] : oracle.put_pixels_tab[slot];
                qpel_mc_func *lgot = avg ? candidate.avg_pixels_tab[slot] : candidate.put_pixels_tab[slot];
                for (int phase = 0; phase < 16; ++phase) {
                    reset(&p);
                    lref[phase](p.expected + origin, p.a + origin, stride);
                    lgot[phase](p.actual + origin, p.a + origin, stride);
                    if (memcmp(p.expected, p.actual, EXTENT)) {
                        fprintf(stderr, "luma mismatch trial %d width %d phase %d average %d\n",
                                trial, 16 >> slot, phase, avg);
                        return 1;
                    }
                    ++luma;
                }
                h264_chroma_mc_func cref = avg ? oracle.avg_chroma_pixels_tab[slot] : oracle.put_chroma_pixels_tab[slot];
                h264_chroma_mc_func cgot = avg ? candidate.avg_chroma_pixels_tab[slot] : candidate.put_chroma_pixels_tab[slot];
                for (unsigned h = 0; h < sizeof(heights) / sizeof(heights[0]); ++h) {
                    for (int phase = 0; phase < 64; ++phase) {
                        reset(&p);
                        int x = phase & 7, y = phase >> 3;
                        cref(p.expected + origin, p.a + origin, stride, heights[h], x, y);
                        cgot(p.actual + origin, p.a + origin, stride, heights[h], x, y);
                        if (memcmp(p.expected, p.actual, EXTENT)) {
                            fprintf(stderr, "chroma mismatch trial %d width %d height %d phase %d,%d average %d\n",
                                    trial, 8 >> slot, heights[h], x, y, avg);
                            return 1;
                        }
                        ++chroma;
                    }
                }
            }
            for (int scaled = 0; scaled <= 1; ++scaled) {
                int unit = scaled ? 32 : 16384;
                int w1 = trial % 7 == 0 ? 0 : trial % 7 == 1 ? unit : random_word() % (unit + 1);
                int w2 = unit - w1 - (trial % 3 == 0 && w1 < unit);
                reset(&p);
                oracle.rv40_weight_pixels_tab[scaled][slot](p.expected + origin, p.a + origin, p.b + origin, w1, w2, stride);
                candidate.rv40_weight_pixels_tab[scaled][slot](p.actual + origin, p.a + origin, p.b + origin, w1, w2, stride);
                if (memcmp(p.expected, p.actual, EXTENT)) {
                    fprintf(stderr, "weight mismatch trial %d width %d weights %d,%d scaled %d\n",
                            trial, 16 >> slot, w1, w2, scaled);
                    return 1;
                }
                ++weights;
            }
        }
    }
    printf("%u luma, %u chroma and %u temporal weight blocks matched the stock RV40 table\n",
           luma, chroma, weights);
    return check_edges(&oracle, &candidate);
}
