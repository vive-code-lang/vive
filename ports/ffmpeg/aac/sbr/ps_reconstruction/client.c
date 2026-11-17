/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavcodec/aacps.h"

static PSContext ps;
static DECLARE_ALIGNED(32, INTFLOAT, left)[2][38][64];
static DECLARE_ALIGNED(32, INTFLOAT, right)[2][38][64];
static uint32_t rng = 17;

static unsigned next(void)
{
    rng = 1664525U * rng + 1013904223U;
    return rng >> 8;
}

static void parameters(int frame)
{
    static const int counts[] = { 10, 20, 34 };
    static const int angles[] = { 5, 11, 17 };
    PSCommonContext *c = &ps.common;
    c->num_env_old = c->num_env;
    c->num_env = frame % 6;
    c->is34bands_old = c->is34bands;
    c->is34bands = frame / 3 % 2;
    c->iid_quant = frame / 2 % 2;
    c->icc_mode = frame % 6;
    c->enable_ipdopd = frame / 4 % 2;
    c->nr_iid_par = counts[frame % 3];
    c->nr_icc_par = counts[frame / 2 % 3];
    c->nr_ipdopd_par = angles[frame / 4 % 3];
    c->border_position[0] = -1;
    for (int e = 0; e < c->num_env; e++) {
        c->border_position[e + 1] = (e + 1) * 32 / c->num_env - 1;
        if (frame % 7 == 0 && e + 1 < c->num_env)
            c->border_position[e + 1] = c->border_position[e];
        for (int b = 0; b < 34; b++) {
            int range = c->iid_quant ? 15 : 7;
            c->iid_par[e][b] = (int)(next() % (range * 2 + 1)) - range;
            c->icc_par[e][b] = next() % 8;
            c->ipd_par[e][b] = next() % 8;
            c->opd_par[e][b] = next() % 8;
        }
    }
}

#define EMIT(field) do { \
    printf("%d %s %zu\n", frame, #field, sizeof(field)); \
    if (fwrite(field, 1, sizeof(field), stdout) != sizeof(field)) return 1; \
} while (0)

int main(int argc, char **argv)
{
    if (argc == 2 && atoi(argv[1]))
        av_force_cpu_flags(0);
    AAC_RENAME(ff_ps_init)();
    AAC_RENAME(ff_psdsp_init)(&ps.dsp);
    for (int frame = 0; frame < 48; frame++) {
        parameters(frame);
        for (int c = 0; c < 2; c++)
            for (int t = 0; t < 38; t++)
                for (int k = 0; k < 64; k++) {
                    int value = (int)(next() & 0x3ffff) - 0x20000;
#if USE_FIXED
                    left[c][t][k] = value;
#else
                    left[c][t][k] = value * (1.0f / 65536);
#endif
                    right[c][t][k] = 0;
                }
        if (AAC_RENAME(ff_ps_apply)(&ps, left, right, (frame * 19) % 65))
            return 1;
        EMIT(left); EMIT(right); EMIT(ps.in_buf); EMIT(ps.delay); EMIT(ps.ap_delay);
        EMIT(ps.peak_decay_nrg); EMIT(ps.peak_decay_diff_smooth); EMIT(ps.power_smooth);
        EMIT(ps.H11); EMIT(ps.H12); EMIT(ps.H21); EMIT(ps.H22); EMIT(ps.opd_hist); EMIT(ps.ipd_hist);
    }
    return ferror(stdout) != 0;
}
