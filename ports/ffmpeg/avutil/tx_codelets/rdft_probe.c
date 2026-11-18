/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/tx.h"

union Samples { double d[192]; float f[384]; int32_t q[384]; };
static const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
static const uint64_t packing[] = { 0, AV_TX_REAL_TO_REAL, AV_TX_REAL_TO_IMAGINARY };
static const int lengths[] = { 1,2,3,4,6,8,10,12,14,16,18,20,24,30,32,34,36,48,60,62,64,66 };
static const double gains[] = { 1, 0.5, -0.25, 0.1 };
static unsigned calls, transforms;

static void observe(int type, int n, int inverse, int form, int inplace, int rounding,
                    int gain, int pattern, int cpu)
{
    unsigned width = type == AV_TX_DOUBLE_RDFT ? 8 : 4;
    union Samples input, output;
    memset(&input, 0xd9, sizeof input);
    memset(&output, 0x69, sizeof output);
    uint32_t prng = 3;
    for (int i=0; i<n+3; i++) {
        prng = 1664525 * prng + 1013904223;
        int value = pattern ? (int)(prng >> 13) - 262144 : (i % 9)-4;
        if (type == AV_TX_FLOAT_RDFT) input.f[4+i] = value * 0x1p-17f;
        if (type == AV_TX_DOUBLE_RDFT) input.d[4+i] = value * 0x1p-17;
        if (type == AV_TX_INT32_RDFT) input.q[4+i] = pattern ? value : (int32_t)(value * 37);
    }
    void *src = (uint8_t *)&input + 4*width;
    void *dst = inplace ? src : (uint8_t *)&output + 4*width;
    double d=gains[gain]; float f=(float)d;
    AVTXContext *s = NULL;
    av_tx_fn fn = NULL;
    uint64_t flags = AV_TX_UNALIGNED | packing[form] | (inplace ? AV_TX_INPLACE : 0);
    feclearexcept(FE_ALL_EXCEPT); errno=0;
    int rc=av_tx_init(&s,&fn,type,inverse,n,type==AV_TX_DOUBLE_RDFT ? (void *)&d : (void *)&f,flags);
    int error=errno, exceptions=fetestexcept(FE_ALL_EXCEPT);
    printf("init %u %d %d %d %d %d %d %d %d %d %d %x %d\n",calls++,cpu,type,n,inverse,form,inplace,rounding,gain,pattern,rc,exceptions,error);
    if (rc<0) return;
    transforms++;
    feclearexcept(FE_ALL_EXCEPT); errno=0;
    fn(s,dst,src,(ptrdiff_t)(1+pattern)*width);
    error=errno;exceptions=fetestexcept(FE_ALL_EXCEPT);
    printf("result %x %d ",exceptions,error);
    /* Include guard samples before and after the logical range and input effects. */
    fwrite(&input, width, n+10, stdout);
    fwrite(&output, width, n+10, stdout);
    putchar('\n');
    av_tx_uninit(&s);
}

int main(void)
{
    int cpu=av_get_cpu_flags();
    for (int native=0; native<2; native++) {
        av_force_cpu_flags(native ? cpu : 0);
        for (int t=AV_TX_FLOAT_RDFT; t<=AV_TX_INT32_RDFT; t++)
            for (unsigned n=0; n<sizeof(lengths)/sizeof(*lengths); n++)
                for (int inv=0; inv<2; inv++) for (int form=0; form<3; form++)
                    for (int in=0; in<2; in++) for (int k=0; k<4; k++) for (int pattern=0; pattern<2; pattern++) {
                        if (fesetround(modes[k])) return 1;
                        int gain=(n+form+in+k+pattern)%4;
                        observe(t,lengths[n],inv,form,in,k,gain,pattern,native);
                    }
    }
    av_force_cpu_flags(-1); fesetround(FE_TONEAREST);
    fprintf(stderr, "%u public RDFT initializations, %u transforms\n",calls,transforms);
    return 0;
}
