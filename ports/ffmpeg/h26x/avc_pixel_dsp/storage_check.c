/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/h264dsp.h"
#include "libavutil/cpu.h"
#include "avc_pixel_dsp_adapter.h"
#include <stdio.h>
#include <string.h>

/* A damaged picture can reach the deblocking filter with out-of-domain samples.
 * Compare the entire native storage, including inactive lanes and neighbors. */
typedef struct Buffer { _Alignas(64) uint16_t p[24][64]; } Buffer;
typedef void (*Filter)(uint8_t *, ptrdiff_t, int, int, int8_t *);
static uint32_t state = UINT32_C(0x102264);
static unsigned next(unsigned n)
{
    state = 1664525 * state + 1013904223;
    return (state >> 8) % n;
}

static int compare(Filter native, Filter checked, int which, int lanes, unsigned n)
{
    Buffer a, b;
    const int vertical = which == 0 || which == 3, reversed = n & 1;
    const int step = reversed ? -64 : 64, row = reversed ? 18 : 3;
    uint16_t *base = &a.p[row][8];
    int alpha = next(256), beta = next(19);
    int8_t limits[4];
    for (int j = 0; j < 4; j++) limits[j] = n % 37 ? next(16) : next(256);
    for (int y = 0; y < 24; y++)
        for (int x = 0; x < 64; x++)
            a.p[y][x] = next(65536);
    for (int y = 0; y < 4 * lanes; y++) {
        uint16_t *q = base + (vertical ? y : step * y);
        int dx = vertical ? step : 1;
        switch ((y / 2 + n) % 5) {
        case 0: case 1: {
            unsigned v = next(65536);
            for (int x = -2; x <= 1; x++) q[x*dx] = (v - 15 + next(31)) & 65535;
            break;
        }
        case 2:
            q[-2*dx] = 2507; q[-dx] = 4682; q[0] = 849; q[dx] = 859;
            break;
        case 3:
            q[-2*dx] = 877; q[-dx] = 882; q[0] = 971; q[dx] = 976;
            break;
        }
    }
    memcpy(&b, &a, sizeof(a));
    native((uint8_t *)base, step*2, alpha, beta, limits);
    checked((uint8_t *)&b.p[row][8], step*2, alpha, beta, limits);
    if (memcmp(&a, &b, sizeof(a))) {
        for (int y = 0; y < 24; y++) for (int x = 0; x < 64; x++) {
            if (a.p[y][x] == b.p[y][x]) continue;
            fprintf(stderr, "case %u callback %d lanes %d; alpha/beta %d/%d tc %d %d %d %d; at %d,%d: %u != %u\n",
                    n, which, lanes, alpha,beta,limits[0],limits[1],limits[2],limits[3],
                    x,y,a.p[y][x],b.p[y][x]);
            return 1;
        }
    }
    return 0;
}

int main(void)
{
    const int flags = av_get_cpu_flags();
    unsigned count = 0;
    for (int use = 0; use < 2; use++) for (int fmt = 1; fmt <= 3; fmt++) {
        H264DSPContext a = {0}, b = {0};
        av_force_cpu_flags(use ? flags : 0);
        ff_h264dsp_init(&a, 10, fmt);
        avc_pixel_dsp_init(&b, 10, fmt);
        Filter native[] = {a.v_loop_filter_chroma, a.h_loop_filter_chroma, a.h_loop_filter_chroma_mbaff, a.v_loop_filter_luma, a.h_loop_filter_luma};
        Filter checked[] = {b.v_loop_filter_chroma, b.h_loop_filter_chroma, b.h_loop_filter_chroma_mbaff, b.v_loop_filter_luma, b.h_loop_filter_luma};
        int lanes[] = {2, fmt == 1 ? 2 : 4, fmt == 1 ? 1 : 2, 4, 4};
        for (int i = 0; i < 5; i++) for (unsigned j = 0; j < 1024; j++) {
            if (compare(native[i], checked[i], i, lanes[i], j)) return 1;
            ++count;
        }
    }
    printf("%u native deblocking storage comparisons across scalar and dispatched tables\n", count);
    return 0;
}
