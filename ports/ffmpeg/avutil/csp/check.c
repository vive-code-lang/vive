/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The boundary cases keep the inverse's one-thousandth threshold observable. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/csp.h"

static uint64_t bits(double value) { uint64_t rep; memcpy(&rep, &value, 8); return rep; }

static AVRational *component(AVColorPrimariesDesc *d, int j)
{
    AVCIExy *p[4] = { &d->wp, &d->prim.r, &d->prim.g, &d->prim.b };
    return j & 1 ? &p[j / 2]->y : &p[j / 2]->x;
}

static void inverse(const AVColorPrimariesDesc *original)
{
    static const int increments[] = {-102, -101, -100, -99, -1, 0, 1, 99, 100, 101, 102};
    for (int slot = 0; slot < 8; slot++) {
        for (unsigned k = 0; k < sizeof(increments) / sizeof(*increments); k++) {
            AVColorPrimariesDesc d = *original;
            AVRational *q = component(&d, slot);
            *q = av_add_q(*q, (AVRational){increments[k], 100000});
            printf("single %d %d %d\n", slot, increments[k], av_csp_primaries_id_from_desc(&d));
            q = component(&d, (slot + 3) % 8);
            *q = av_sub_q(*q, (AVRational){11, 131071});
            printf("double %d\n", av_csp_primaries_id_from_desc(&d));
        }
        static const AVRational atypical[] = {{0,0}, {1,0}, {-1,0}, {1,3}, {3,-7},
            {2147483647,2147483646}, {1400000011,2100000049}, {-2147483647,2147483646}};
        for (unsigned i = 0; i < sizeof(atypical)/sizeof(*atypical); i++) {
            AVColorPrimariesDesc d = *original;
            *component(&d, slot) = atypical[i];
            printf("rational %d %d\n", slot, av_csp_primaries_id_from_desc(&d));
        }
    }
}

int main(void)
{
    for (int i = -2; i <= 260; i++) {
        const AVLumaCoefficients *coef = av_csp_luma_coeffs_from_avcsp(i);
        printf("matrix %d", i);
        if (coef) printf(" %d/%d %d/%d %d/%d %d", coef->cr.num,coef->cr.den,
                         coef->cg.num,coef->cg.den,coef->cb.num,coef->cb.den,
                         coef == av_csp_luma_coeffs_from_avcsp(i));
        putchar('\n');
        printf("gamma %d %"PRIx64" %"PRIx64"\n", i, bits(av_csp_approximate_trc_gamma(i)),
               bits(av_csp_approximate_eotf_gamma(i)));
        const AVColorPrimariesDesc *prm = av_csp_primaries_desc_from_id(i);
        if (!prm) continue;
        AVColorPrimariesDesc d = *prm;
        printf("primaries %d %d %d", i, av_csp_primaries_id_from_desc(prm), prm == av_csp_primaries_desc_from_id(i));
        for (int j = 0; j < 8; j++) { AVRational q = *component(&d,j); printf(" %d/%d",q.num,q.den); }
        putchar('\n');
        inverse(prm);
        for (int j = 0; j < 8; j++) {
            AVRational *q = component(&d,j); q->num *= -3; q->den *= -3;
            printf("equivalent %d\n", av_csp_primaries_id_from_desc(&d));
        }
    }
    return 0;
}
