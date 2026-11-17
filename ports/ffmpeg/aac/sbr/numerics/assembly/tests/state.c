/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacsbr.h"
#include "libavcodec/sbr.h"
#include "libavcodec/sbrdsp.h"
#include "libavutil/cpu.h"
#include "libavutil/internal.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/mem_internal.h"
#include "pinned_assembly.h"
#include <sbr_assembly_adapter.h>

static char diagnostic[160];
static uint32_t seed = 7919;

static uint32_t next_word(void)
{
    seed = seed * 1664525u + 1013904223u;
    return seed;
}

static INTFLOAT sample(void)
{
    int v = (int)(next_word() >> 13) - 262144;
#if USE_FIXED
    return v;
#else
    return v * (1.f / 1024);
#endif
}

static AAC_FLOAT level(void)
{
#if USE_FIXED
    return (SoftFloat){0x20000000 + (int)(next_word() >> 3), (int)(next_word() % 5) - 1};
#else
    return (float)(1 + (next_word() >> 13)) * (1.f / 1048576);
#endif
}

static void capture(void *avcl, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vsnprintf(diagnostic, sizeof(diagnostic), fmt, args);
}

static int compare(int id, int reset, int mode, int bands, int bad, int grid)
{
    SpectralBandReplication *original = av_mallocz(sizeof(*original)), *checked = av_malloc(sizeof(*checked));
    INTFLOAT (*high)[40][2] = av_malloc(64 * sizeof(*high));
    char expected[sizeof(diagnostic)];
    if (!original || !checked || !high)
        return 1;
    SBRData *x = &original->data[0];
    original->reset = reset;
    original->bs_smoothing_mode = mode;
    original->kx[1] = bands == 1 ? 63 : 15 + (id & 1);
    original->m[1] = bands;
    x->t_env_num_env_old = 14 + id % 4;
    x->bs_num_env = 3;
    x->t_env[0] = id % 3;
    x->t_env[1] = 5;
    x->t_env[2] = 11;
    x->t_env[3] = grid;
    x->f_indexnoise = 499 + id % 13;
    x->f_indexsine = id & 3;
    int attack[2] = { bad ? 1 : id % 4 - 1, id % 5 == 0 ? 2 : -1 };
    AAC_RENAME(ff_sbrdsp_init)(&original->dsp);
    for (int i = 0; i < 38; ++i)
        for (int k = 0; k < 64; ++k)
            for (int c = 0; c < 2; ++c)
                x->Y[0][i][k][c] = sample();
    for (int k = 0; k < 64; ++k)
        for (int i = 0; i < 40; ++i)
            for (int c = 0; c < 2; ++c)
                high[k][i][c] = sample();
    for (int i = 0; i < 42; ++i)
        for (int m = 0; m < 48; ++m) {
            x->g_temp[i][m] = level();
            x->q_temp[i][m] = level();
        }
    for (int e = 0; e < 3; ++e)
        for (int m = 0; m < 48; ++m) {
            original->gain[e][m] = level();
            original->q_m[e][m] = level();
            original->s_m[e][m] = level();
#if USE_FIXED
            if (e == attack[0] || e == attack[1]) {
                const int exponents[] = {21, -9, -10, -11, 2};
                original->s_m[e][m].exp = exponents[m % 5];
            }
#endif
        }
#if USE_FIXED
    if (bad)
        original->s_m[1][bad == 1 ? 3 : bands - 1].exp = bad == 1 ? 23 : 22;
#endif
    memcpy(checked, original, sizeof(*checked));
    SBRData *y = &checked->data[0];
    diagnostic[0] = 0;
    pinned_assemble(x->Y[0], high, original, x, attack);
    strcpy(expected, diagnostic);
    diagnostic[0] = 0;
    sbr_hf_assemble(y->Y[0], high, checked, y, attack);
    int ok = !memcmp(x->Y[0], y->Y[0], sizeof(x->Y[0])) &&
             !memcmp(x->g_temp, y->g_temp, sizeof(x->g_temp)) &&
             !memcmp(x->q_temp, y->q_temp, sizeof(x->q_temp)) &&
             x->f_indexnoise == y->f_indexnoise && x->f_indexsine == y->f_indexsine &&
             !strcmp(expected, diagnostic) && (!!expected[0] == !!bad);
    if (!ok)
        fprintf(stderr, "case %d: Y %d, gain %d, noise %d, indices %u/%u %u/%u, logs '%s'/'%s'\n",
                id, memcmp(x->Y[0], y->Y[0], sizeof(x->Y[0])), memcmp(x->g_temp, y->g_temp, sizeof(x->g_temp)),
                memcmp(x->q_temp, y->q_temp, sizeof(x->q_temp)), x->f_indexnoise, y->f_indexnoise,
                x->f_indexsine, y->f_indexsine, expected, diagnostic);
    av_free(original);
    av_free(checked);
    av_free(high);
    return !ok;
}

int main(void)
{
    av_log_set_callback(capture);
    av_force_cpu_flags(0);
    const int bands[] = {1, 5, 32, 48};
    const int grids[] = {15, 16, 19};
    int id = 0;
    for (int reset = 0; reset < 2; ++reset)
        for (int mode = 0; mode < 2; ++mode)
            for (int b = 0; b < 4; ++b)
                for (int g = 0; g < 3; ++g)
                    if (compare(id++, reset, mode, bands[b], 0, grids[g]))
                        return 1;
#if USE_FIXED
    for (int bad = 1; bad <= 2; ++bad)
        if (compare(id++, 1, 0, 5, bad, 16))
            return 1;
#endif
    printf("%s: %d complete assembly states, histories and diagnostics match\n", USE_FIXED ? "fixed" : "float", id);
    return 0;
}
