/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/csp.h"
#include "libswscale/csputils.h"
#include "libswscale/format.h"

static void dump(const char *kind, int a, int b, const float *value, int n)
{
    printf("%s %d %d", kind, a, b);
    for (int j = 0; j < n; j++) {
        uint32_t bits;
        memcpy(&bits, value + j, sizeof(bits));
        printf(" %08x", bits);
    }
    putchar('\n');
}

static void matrix(const char *name, int a, int b, SwsMatrix3x3 m)
{ dump(name, a, b, m.m[0], 9); }

static void operators(void)
{
    uint32_t state = 38971;
    for (int k = 0; k < 256; k++) {
        SwsMatrix3x3 a, b, product;
        float sample[3];
        for (int j = 0; j < 21; j++) {
            state = 1664525u * state + 1013904223u;
            uint32_t raw = (state & 0x807fffffu) | ((116u + (state >> 20) % 25u) << 23);
            float v;
            memcpy(&v, &raw, sizeof(v));
            if (j < 9) a.m[j / 3][j % 3] = v;
            else if (j < 18) b.m[(j - 9) / 3][j % 3] = v;
            else sample[j - 18] = v;
        }
        product = a;
        ff_sws_matrix3x3_mul(&product, &b);
        matrix("multiply", k, 0, product);
        product = a;
        ff_sws_matrix3x3_mul(&product, &product);
        matrix("square-shared", k, 0, product);
        ff_sws_matrix3x3_apply(&a, sample);
        dump("applied", k, 0, sample, 3);
        for (int j = 0; j < 3; j++) {
            product = a;
            ff_sws_matrix3x3_apply(&product, product.m[j]);
            matrix("apply-shared", k, j, product);
        }
        ff_sws_matrix3x3_invert(&a);
        matrix("inverse", k, 0, a);
    }
    SwsMatrix3x3 singular[] = {{{{1,2,3},{1,2,3},{3,0,4}}},
                               {{{0.0f,-0.0f,0.0f},{0,0,0},{0,0,0}}},
                               {{{1e-38f,0,0},{1e-37f,1,0},{0,0,1e38f}}}};
    for (int i = 0; i < 3; i++) {
        ff_sws_matrix3x3_invert(&singular[i]);
        matrix(i == 2 ? "near-singular" : "singular", i, 0, singular[i]);
    }
}

static AVCIExy xy(int x, int y)
{ return (AVCIExy){{x,1000000007},{y,999999937}}; }

int main(void)
{
    operators();
    AVColorPrimariesDesc list[AVCOL_PRI_NB + 8];
    int n = 0;
    for (int id = 0; id < AVCOL_PRI_NB; id++) {
        const AVColorPrimariesDesc *p = av_csp_primaries_desc_from_id(id);
        if (p) list[n++] = *p;
    }
    const int neutral = n;
    AVColorPrimariesDesc custom = list[0];
    custom.prim.r = xy(879101219, 285753449);
    custom.prim.g = xy(172551431, 749201339);
    custom.prim.b = xy(-38121983, 19771223);
    custom.wp = xy(313440257, 312134491);
    list[n++] = custom;
    custom.wp = (AVCIExy){{-3127,-10000},{-329,-1000}};
    list[n++] = custom;
    custom.prim.b = custom.prim.r;
    list[n++] = custom;
    custom.prim.g = custom.wp;
    custom.wp = (AVCIExy){{1,0},{0,0}};
    list[n++] = custom;
    for (int i = 0; i < n; i++) {
        matrix("RGB-XYZ", i, 0, ff_sws_rgb2xyz(list+i));
        matrix("XYZ-RGB", i, 0, ff_sws_xyz2rgb(list+i));
        matrix("RGB-LMS", i, 0, ff_sws_ipt_rgb2lms(list+i));
        matrix("LMS-RGB", i, 0, ff_sws_ipt_lms2rgb(list+i));
        for (int j = 0; j < n; j++) {
            matrix("adaptation", i, j, ff_sws_get_adaptation(&list[i].prim, list[i].wp, list[j].wp));
            printf("superset %d %d %d\n", i, j, ff_prim_superset(&list[i].prim, &list[j].prim));
        }
    }
    printf("primary-sets %d %d\n", neutral, n);
    return 0;
}
