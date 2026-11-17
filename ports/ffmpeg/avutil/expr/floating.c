/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavutil/eval.h"
#include "libavutil/intfloat.h"

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };

typedef struct { int mode, calls; } Callback;

static double flip(void *opaque, double value)
{
    Callback *cb = opaque;
    cb->calls++;
    fesetround(cb->mode);
    feraiseexcept(FE_DIVBYZERO);
    return value;
}

static unsigned flags(void)
{
    int f = fetestexcept(FE_ALL_EXCEPT);
    return !!(f & FE_INVALID) | (!!(f & FE_DIVBYZERO) << 1) | (!!(f & FE_OVERFLOW) << 2)
         | (!!(f & FE_UNDERFLOW) << 3) | (!!(f & FE_INEXACT) << 4);
}

int main(void)
{
    static const char *const variables[] = { "x", "y", "z", NULL };
    static const char *const names[] = { "flip", NULL };
    double (*const callbacks[])(void *, double) = { flip };
    static const char *const exprs[] = {
        "x", "x+y", "x*y", "x/y", "mod(x,y)", "lerp(x,y,z)", "gauss(x)", "lt(x,y)",
        "gte(x,y)", "gt(x,y)", "lte(x,y)", "eq(x,y)", "not(x)", "between(x,y,z)", "clip(x,y,z)", "isnan(x)",
        "min(x,y)", "max(x,y)", "sgn(x)", "sqrt(x)", "round(x)", "floor(x)", "ceil(x)",
        "bitand(x,y)", "bitor(x,y)", "gcd(x,y)", "st(0,0);st(9,0);st(x,1);ld(0)-ld(9)",
        "st(2,x);random(2)", "flip(x)+y", "if(0,flip(x),y)", "flip(x);x+y"
    };
    static const uint64_t values[][3] = {
        {0x3ff0000000000000,0x3ca0000000000000,0x3ff0000000000001},
        {0xbff0000000000000,0x3c90000000000000,0xbff0000000000001},
        {0x7ff8000000000021,0xc004000000000000,0x4004000000000000},
        {0xbff0000000000000,0xfff8000000000246,0x7ff8000000000091},
        {0x7ff0000000000021,0x3ff0000000000000,0x4000000000000000},
        {0x8000000000000000,0,0x3ff0000000000000},
        {0x7fefffffffffffff,0x4000000000000000,0x0010000000000000},
        {1,0x3fe0000000000000,0x4000000000000000},
        {0x8000000000000001,0x8000000000000000,0x3fe0000000000000},
        {0x41e0000000000000,0xc1e0000000000000,0x41dfffffffffffff},
        {0x43e0000000000000,0x43dfffffffffffff,0xc3e0000000000000},
        {0x43f0000000000000,0x43efffffffffffff,0xbff0000000000000},
        {0xfff0000000000000,0x7ff0000000000000,0},
        {0xc024800000000000,0x4022800000000000,0x3fe0000000000000}
    };
    for (size_t e = 0; e < COUNT(exprs); e++) {
        AVExpr *tree = NULL;
        fesetround(FE_TONEAREST);
        if (av_expr_parse(&tree, exprs[e], variables, names, callbacks, NULL, NULL, 0, NULL))
            return 1;
        for (unsigned m = 0; m < COUNT(rounding); m++) {
            for (size_t i = 0; i < COUNT(values); i++) {
                Callback cb = { rounding[(m + 1) % COUNT(rounding)], 0 };
                double args[3] = { av_int2double(values[i][0]), av_int2double(values[i][1]),
                                   av_int2double(values[i][2]) };
                fesetround(rounding[m]);
                feclearexcept(FE_ALL_EXCEPT);
                double out = av_expr_eval(tree, args, &cb);
                unsigned status = flags();
                int mode = fegetround();
                printf("eval %s %u %zu %016"PRIx64" %u %d %d\n",
                       exprs[e], m, i, av_double2int(out), status, cb.calls,
                       mode == (cb.calls ? cb.mode : rounding[m]));
            }
        }
        av_expr_free(tree);
    }
    static const char *const numbers[] = {
        "0.10000000000000000555KiB", "-0", "-0.000001dB", "1e-316KiB", "1.7e308EB",
        "0x20000000000001", "0xffffffffffffffff", "1e-500tail", "1e500foo",
        "nan(42)B", "-INFdB", "7.2mextra", "0xFFjunk", ".", "0YB"
    };
    for (unsigned m = 0; m < COUNT(rounding); m++) {
        fesetround(rounding[m]);
        for (size_t i = 0; i < COUNT(numbers); i++) {
            char *end;
            feclearexcept(FE_ALL_EXCEPT);
            feraiseexcept(FE_DIVBYZERO);
            errno = 0;
            double out = av_strtod(numbers[i], &end);
            int error = errno;
            printf("number %zu %u %016"PRIx64" %td %u %d\n",
                   i, m, av_double2int(out), end - numbers[i], flags(), error);
        }
    }
    return ferror(stdout) != 0;
}
