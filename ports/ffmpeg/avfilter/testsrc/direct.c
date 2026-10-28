/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "vive_testsrc.h"

typedef struct { uint8_t *mapping, *end; size_t len; } Guard;
static Guard guarded(void)
{
    size_t page = sysconf(_SC_PAGESIZE);
    uint8_t *p = mmap(NULL, 6 * page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED && !mprotect(p + page, 4 * page, PROT_READ|PROT_WRITE));
    return (Guard){p, p + 5 * page, 6 * page};
}
static uint8_t *reset(Guard g, size_t n)
{
    uint8_t *p = g.end - n;
    memset(p - 1, 0xa5, n + 1);
    return p;
}
int main(void)
{
    Guard g[3] = {guarded(), guarded(), guarded()};
    int rgb[] = {0,1,2,3,17,12287,12288};
    for (unsigned i=0; i<sizeof(rgb)/sizeof(*rgb); i++) {
        int n=rgb[i]; uint8_t *p=reset(g[0],n);
        assert(vive_allrgb_row(p,n,4095) == (n==12288));
        for (int k=0;k<n;k++) {
            int x=k/3, values[3]={x&255,255,240+x/256};
            assert(p[k]==values[k%3]);
        }
        assert(p[-1]==0xa5);
    }
    int cases[][3]={{0,4096,4096},{4095,4096,4096},{4096,0,4096},{4096,4095,4096},
                    {4096,4096,0},{4096,4096,3},{4096,4096,4095},{4096,4096,4096}};
    for (unsigned i=0;i<sizeof(cases)/sizeof(*cases);i++) {
        const int *n=cases[i];uint8_t *p[3]={reset(g[0],n[0]),reset(g[1],n[1]),reset(g[2],n[2])};
        int ok=vive_allyuv_row(p[0],n[0],p[1],n[1],p[2],n[2],17);
        assert(ok==(i==sizeof(cases)/sizeof(*cases)-1));
        for (int plane=0;plane<3;plane++) {
            assert(p[plane][-1]==0xa5);
            for (int x=0;x<n[plane];x++) {
                int expected=0xa5;
                if (!plane && (n[0]==4096 || !x))expected=(x<2048?x:4095-x)/8;
                if (plane==1 && n[0]==4096 && (n[1]==4096 || !x))expected=1+16*((x<2048?x:4095-x)&7)+128*(x>=2048);
                if (plane==2 && n[0]==4096 && n[1]==4096)expected=1;
                assert(p[plane][x]==expected);
            }
        }
    }
    uint8_t *a=reset(g[0],4097), *b=reset(g[1],4096), *c=reset(g[2],4096);
    assert(!vive_allyuv_row(a,4096,a+1,4096,c,4096,0));
    for (int i=0;i<4097;i++)assert(a[i]==0xa5);
    assert(!vive_allyuv_row(a,4096,b,4096,b,4096,0));
    assert(!vive_allyuv_row(a,4096,b,4096,c,4096,4096));
    assert(!vive_allrgb_row(a,1,4096));
    for(int i=0;i<4096;i++)assert(a[i]==0xa5&&b[i]==0xa5&&c[i]==0xa5);
    for (int p=0;p<3;p++)assert(!munmap(g[p].mapping,g[p].len));
    puts("{\"guarded_rgb_sizes\":7,\"guarded_yuv_triples\":8,\"overlap_refusals\":2,\"invalid_y\":2}");
}
