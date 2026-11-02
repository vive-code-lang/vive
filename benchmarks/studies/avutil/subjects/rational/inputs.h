/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AVUTIL_RATIONAL_INPUTS_H
#define VIVE_AVUTIL_RATIONAL_INPUTS_H

#include <stdint.h>
#include <stdlib.h>
#include "libavutil/rational.h"

enum { SIZE = 1024 };
static const AVRational rates[] = {
    {24000,1001}, {24,1}, {25,1}, {30000,1001}, {30,1}, {50,1},
    {60000,1001}, {60,1}, {0,0}
};
static const AVRational clocks[] = {
    {1,24}, {1001,24000}, {1,25}, {1,30}, {1001,30000}, {1,48000},
    {1,44100}, {1,90000}, {1,1000}, {1,1000000}, {1,1000000000}, {1000003,1000000000},
    {16,9}, {4,3}, {44100,48000}, {25,1}
};
struct input {
    AVRational a, b, target;
    int64_t n, d;
    double dbl;
    int bound;
};
static struct input data[SIZE];
static uint32_t rng=4625223;
static uint32_t draw(void) { rng=rng*1664525u+1013904223u; return rng; }
static void prepare(void)
{
    for (unsigned i=0; i<SIZE; ++i) {
        struct input *row=&data[i];
        row->a=clocks[(draw() >> 16) % 16];
        row->b=clocks[(draw() >> 16) % 16];
        if (draw() >> 31) row->a.num=-row->a.num;
        row->target=rates[(draw() >> 16)%8];
        row->target.num=row->target.num*16+(int)((draw() >> 16)%5)-2;
        row->target.den*=16;
        row->dbl=(double)row->target.num/row->target.den;
        row->n=(int64_t)row->a.num*row->b.den;
        row->d=(int64_t)row->a.den*row->b.num;
        row->bound=(i&1) ? 1001000 : 2147483647;
    }
}
static uint64_t pack(AVRational v) { return ((uint64_t)(uint32_t)v.num << 32)|(uint32_t)v.den; }
#define VISIT(expr) do { for (size_t i=0;i<iterations;++i) {const struct input *r=&data[i&(SIZE-1)]; sum+=(expr);} } while(0)
static uint64_t time_calls(int operation, size_t iterations)
{
    uint64_t sum=0;
    switch(operation) {
    case 0:
        for (size_t i=0;i<iterations;++i) {
            const struct input *r=&data[i&(SIZE-1)];
            AVRational q;
            int exact=av_reduce(&q.num,&q.den,r->n,r->d,r->bound);
            sum+=pack(q)+(unsigned)exact;
        }
        break;
    case 1: VISIT(pack(av_mul_q(r->a,r->b))); break;
    case 2: VISIT(pack(av_div_q(r->a,r->b))); break;
    case 3: VISIT(pack(av_add_q(r->a,r->b))); break;
    case 4: VISIT(pack(av_sub_q(r->a,r->b))); break;
    case 5: VISIT(pack(av_d2q(r->dbl,r->bound))); break;
    case 6: VISIT((uint32_t)av_nearer_q(r->target,rates[3],rates[4])); break;
    case 7: VISIT((uint32_t)av_find_nearest_q_idx(r->target,rates)); break;
    case 8: VISIT(av_q2intfloat(r->a)); break;
    case 9: VISIT(pack(av_gcd_q(r->a,r->b,r->bound,(AVRational){1,1000}))); break;
    default: exit(2);
    }
    return sum;
}

#endif
