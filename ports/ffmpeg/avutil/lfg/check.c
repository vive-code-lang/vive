/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/lfg.h"

static void state(const char *tag, const AVLFG *s)
{
    printf("%s %08x", tag, (unsigned)s->index);
    for (size_t i = 0; i < 64; i++) printf(" %08x", s->state[i]);
    putchar('\n');
}

static void binary_seeds(void)
{
    static const unsigned lengths[] = {0,1,2,3,7,15,16,31,32,33,63,64,65,127,128,129,255,256,257,513,1023,4097};
    static const int deltas[] = {-60,-17,-1,0,3,16,127,220,256,257,260,319};
    uint8_t *area = malloc(8192);
    for (size_t l = 0; l < sizeof(lengths)/sizeof(*lengths); l++) {
        for (size_t d = 0; d < sizeof(deltas)/sizeof(*deltas); d++) {
            for (size_t i = 0; i < 8192; i++) area[i] = (unsigned char)(i * 89 + i / 3 + 17);
            AVLFG *c = (AVLFG *)(area + 128);
            int rc = av_lfg_init_from_data(c, area + 128 + deltas[d], lengths[l]);
            printf("seed %d %u %d\n", rc, lengths[l], deltas[d]);
            state("derived", c);
            unsigned a = av_lfg_get(c), b = av_mlfg_get(c);
            printf("draw %08x %08x\n", a, b);
        }
    }
    free(area);
    AVLFG c;
    memset(&c, 0x4c, sizeof(c));
    int rc = av_lfg_init_from_data(&c, NULL, 0xffffffffU);
    printf("large %d\n", rc);
    state("preserved", &c);
}

static uint64_t repr(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }

static void gaussian(void)
{
    static const int rounding[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    static const uint32_t special[][2] = {{0,0},{0xffffffff,0xffffffff},{0,0x7fffffff},
        {1,0x80000000},{0x7fffffff,0x80000000},{0x80000000,0x80000000},
        {0xab8fed01,0xc2aa3911}};
    for (size_t mode = 0; mode < sizeof(rounding)/sizeof(*rounding); mode++) {
        fesetround(rounding[mode]);
        for (unsigned i = 0; i < 64; i++) {
            AVLFG s; memset(&s, 0x62, sizeof(s)); av_lfg_init(&s, i * 3141592653U + 1);
            if (i < sizeof(special)/sizeof(*special)) {
                s.state[9] = special[i][0]; s.state[40] = 0;
                s.state[10] = special[i][1]; s.state[41] = 0;
            }
            for (int j = 0; j < 8; j++) {
                double pair[2];
                feclearexcept(FE_ALL_EXCEPT);
                av_bmg_get(&s, pair);
                printf("gauss %zu %u %d %d %016"PRIx64" %016"PRIx64" %x\n",
                       mode,i,j,s.index,repr(pair[0]),repr(pair[1]),fetestexcept(FE_ALL_EXCEPT));
            }
        }
    }
    fesetround(FE_TONEAREST);
}

int main(void)
{
    for (int i = 0; i < 64; i++) {
        AVLFG c; memset(&c,i,sizeof(c)); av_lfg_init(&c, 0xb5297a4dU * i);
        state("init",&c);
        for (int j = 0; j < 153; j++) {
            unsigned u = (i+j)%3 ? av_lfg_get(&c) : av_mlfg_get(&c);
            printf("value %d %08x\n",j,u);
        }
        state("end",&c);
    }
    binary_seeds();
    gaussian();
    return 0;
}
