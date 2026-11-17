/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx.h"

static void fill(uint8_t *p, unsigned slots, int kind, unsigned seed)
{
    for (unsigned i = 0; i < slots; i++) {
        int32_t v = (int32_t)((i * 0x45d9f3bU + seed * 0x85ebca6bU) ^ (i >> 3));
        if (kind == 2) memcpy(p + 4*i, &v, 4);
        else if (kind == 1) {
            double value = v / 2147483648.0;
            memcpy(p + 8*i, &value, 8);
        } else {
            float value = v / 2147483648.0f;
            memcpy(p + 4*i, &value, 4);
        }
    }
}

/* av_tx_init observes the caller's floating-point environment, even before
 * the first transform is executed. Include subnormal and signaling gains. */
static void gain_edges(enum AVTXType first, enum AVTXType last)
{
    const uint32_t single[] = {
        0, 0x80000000, 1, 3, 0x00800000, 0x3f800000, 0x7fc00067, 0x7f800067, 0x7f800000,
    };
    const uint64_t dual[] = {
        0, UINT64_C(0x8000000000000000), 1, 3, UINT64_C(0x0010000000000000),
        UINT64_C(0x3ff0000000000000), UINT64_C(0x7ff8000000000067),
        UINT64_C(0x7ff0000000000067), UINT64_C(0x7ff0000000000000),
    };
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    const int lengths[] = { 2, 4, 8, 16, 30 };
    const int flags = av_get_cpu_flags();
    unsigned calls = 0;
    for (int cpu = 0; cpu < 2; cpu++) {
        av_force_cpu_flags(cpu ? flags : 0);
        for (int type = first; type <= last; type++)
        for (int inv = 0; inv <= 1; inv++)
        for (unsigned n = 0; n < sizeof(lengths) / sizeof(*lengths); n++)
        for (int mode = 0; mode < 4; mode++)
        for (unsigned i = 0; i < sizeof(single) / sizeof(*single); i++) {
            float f;
            double d;
            memcpy(&f, &single[i], sizeof(f));
            memcpy(&d, &dual[i], sizeof(d));
            const void *scale = (type - AV_TX_FLOAT_DCT) % 3 == 1 ? (const void *)&d : &f;
            AVTXContext *ctx = NULL;
            av_tx_fn transform = NULL;
            fesetround(modes[mode]);
            feclearexcept(FE_ALL_EXCEPT);
            errno = 0;
            int rc = av_tx_init(&ctx, &transform, type, inv, lengths[n], scale, AV_TX_UNALIGNED);
            int error = errno, exceptions = fetestexcept(FE_ALL_EXCEPT);
            printf("%d %d %d %d %d %u %d %d %x\n",
                   cpu, type, inv, lengths[n], mode, i, rc, error, exceptions);
            av_tx_uninit(&ctx);
            calls++;
        }
    }
    av_force_cpu_flags(-1);
    fesetround(FE_TONEAREST);
    fprintf(stderr, "%u public gain, rounding and errno observations\n", calls);
}

int main(int argc, char **argv)
{
    enum AVTXType first = AV_TX_FLOAT_DCT, last = AV_TX_INT32_DST_I;
    if (argc == 2 && !strcmp(argv[1], "type1")) first = AV_TX_FLOAT_DCT_I;
    else if (argc == 2 && !strcmp(argv[1], "type23")) last = AV_TX_INT32_DCT;
    else if (argc != 1) return 2;
    const int lengths[] = {2,3,4,6,8,10,14,16,18,24,30,32,34,64,66};
    const unsigned cpu = av_get_cpu_flags(); unsigned serial = 0, accepted = 0;
    for (unsigned native=0; native<2; native++) {
        av_force_cpu_flags(native ? cpu : 0);
        for (int type=first; type<=last; type++) {
            const int kind=(type-AV_TX_FLOAT_DCT)%3, width=kind==1?8:4;
            for (unsigned len=0; len<sizeof(lengths)/sizeof(*lengths); len++) {
                int n=lengths[len]; unsigned slots=(n*2+8)*4;
                size_t bytes=slots*(size_t)width;
                uint8_t *input=av_malloc(bytes), *output=av_malloc(bytes);
                if (!input || !output) return 2;
                for (int inv=0; inv<=1; inv++) for (int mode=0; mode<4; mode++) {
                    AVTXContext *s=NULL; av_tx_fn cb=NULL; unsigned long long flags=0;
                    if (mode&1) flags|=AV_TX_INPLACE;
                    if (mode&2) flags|=AV_TX_UNALIGNED;
                    for (int gain=0; gain<3; gain++) {
                        float sf=gain==1?0.5f:-0.75f; double sd=sf;
                        const void *scale=gain ? (kind==1 ? (const void *)&sd : &sf) : NULL;
                        int rc=av_tx_init(&s,&cb,type,inv,n,scale,flags);
                        printf("init %u %d %d %d %d %d %d\n",serial++,type,n,inv,mode,gain,rc);
                        if (rc<0) continue;
                        accepted++;
                        for (int pitch_id=0; pitch_id<3; pitch_id++) {
                            int stride=(pitch_id+1)*width;
                            fill(input,slots,kind,serial+pitch_id);
                            memset(output,0xa5,bytes);
                            unsigned offset=(mode&2)?width:0;
                            uint8_t *in=input+offset, *out=(mode&1)?in:output+offset;
                            feclearexcept(FE_ALL_EXCEPT);cb(s,out,in,stride);
                            int exceptions=fetestexcept(FE_ALL_EXCEPT);
                            fwrite(&exceptions,sizeof(exceptions),1,stdout);
                            fwrite(input,1,bytes,stdout);fwrite(output,1,bytes,stdout);
                        }
                        av_tx_uninit(&s);
                    }
                }
                av_free(input);av_free(output);
            }
        }
    }
    av_force_cpu_flags(-1);
    gain_edges(first, last);
    fprintf(stderr,"%u admissions, %u selected, %u calls\n",serial,accepted,3*accepted);
    return 0;
}
