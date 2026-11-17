/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/sbrdsp.h"
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t seed = 0xd01b708c;
static uint32_t next(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static INTFLOAT sample(void)
{
#if USE_FIXED
    return (int32_t)next() >> 5;
#else
    uint32_t n = next();
    return av_int2float((n & 0x807fffffU) | ((107U + (next() % 22)) << 23));
#endif
}

static AAC_FLOAT gain(int index)
{
#if USE_FIXED
    return (SoftFloat){ (int32_t)next() >> 2, index % 11 == 0 ? -48 : (int)(next() % 18) - 4 };
#else
    return sample();
#endif
}

static void emit(const char *name, int test, const void *data, size_t size)
{
    printf("%s %d %zu\n", name, test, size);
    fwrite(data, 1, size, stdout);
}

int main(int argc, char **argv)
{
    SBRDSPContext d;
    av_force_cpu_flags(atoi(argv[1]));
    av_log_set_level(AV_LOG_QUIET);
    AAC_RENAME(ff_sbrdsp_init)(&d);
    for (int t = 0; t < 192; t++) {
        _Alignas(32) INTFLOAT raw[320], a[320], b[320], x[40][2], z[40][2], high[16][40][2];
        _Alignas(32) AAC_FLOAT tones[16], gains[16];
        int n = ((t % 4) + 1) * 4;
        int start = t % 3;
#if ARCH_X86 && !USE_FIXED
        /* The stock SSE predictor loads two complex slots at an aligned address. */
        if (atoi(argv[1]) != 0)
            start = (t & 1) * 2;
#endif
        int end = start + 2 + 2 * (t % 16);
        if (atoi(argv[1]) == 0 && (t % 16) == 0)
            end = start;
        for (int j = 0; j < 320; j++) { raw[j] = sample(); b[j] = sample(); }
        for (int j = 0; j < 40; j++) {
            x[j][0] = sample(); x[j][1] = sample();
        }
        for (int i = 0; i < 16; i++) {
            tones[i] = gain(i);
            gains[i] = gain(i+t);
#if USE_FIXED
            if ((i+t)%3==0) tones[i].mant = 0;
            if (t%35==0 && i==2) {
                tones[i].mant = 1; tones[i].exp = 24;
            }
#else
            if ((i+t)%3==0) tones[i] = 0;
#endif
            for (int j = 0; j < 40; j++)
                for (int k = 0; k < 2; k++) high[i][j][k] = sample();
        }
        memcpy(a, raw, sizeof(a)); d.sum64x5(a); emit("sum64",t,a,sizeof(a));
        memcpy(a, raw, sizeof(a)); d.neg_odd_64(a); emit("neg",t,a,64*sizeof(*a));
        memcpy(a, raw, sizeof(a)); d.qmf_pre_shuffle(a); emit("pre",t,a,128*sizeof(*a));
        d.qmf_post_shuffle((INTFLOAT (*)[2])a, raw); emit("post",t,a,64*sizeof(*a));
        d.qmf_deint_neg(a, raw); emit("deint",t,a,64*sizeof(*a));
        d.qmf_deint_bfly(a, raw, b); emit("butterfly",t,a,128*sizeof(*a));
        memcpy(z, x, sizeof(z));
        d.hf_gen(z + 2,x + 2,raw+2,b+2,sample(),start,end);
        emit("prediction",t,z,sizeof(z));
        memcpy(z, x, sizeof(z));
        d.hf_g_filt(z,(const INTFLOAT (*)[40][2])high,gains,n,t%40);
        emit("gain",t,z,sizeof(z));
        for (int phase=0; phase<4; phase++) {
            memcpy(z,x,sizeof(z));
            d.hf_apply_noise[phase](z, tones, gains, (int)(next() & 511), t & 1, n);
            emit("noise",t*4+phase,z,sizeof(z));
        }
    }
    return 0;
}
