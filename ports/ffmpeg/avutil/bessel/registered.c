/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include "libavutil/common.h"
#include "libavutil/intfloat.h"
#include "libavutil/mathematics.h"

static void sample(uint64_t bits)
{
    double x = av_int2double(bits);
    feclearexcept(FE_ALL_EXCEPT);
    errno = 0;
    double value = av_bessel_i0(x);
    int error = errno;
    int flags = fetestexcept(FE_ALL_EXCEPT);
    uint64_t raw = av_double2int(value);
    fwrite(&raw, sizeof(raw), 1, stdout);
    fwrite(&flags, sizeof(flags), 1, stdout);
    fwrite(&error, sizeof(error), 1, stdout);
}

int main(void)
{
    static const uint64_t edges[] = {
        0, 1, UINT64_C(0x000fffffffffffff), UINT64_C(0x0010000000000000),
        UINT64_C(0x3ff0000000000000), UINT64_C(0x402dffffffffffff),
        UINT64_C(0x402e000000000000), UINT64_C(0x402e000000000001),
        UINT64_C(0x40862e42fefa39ef), UINT64_C(0x40862e42fefa39f0),
        UINT64_C(0x7fefffffffffffff), UINT64_C(0x7ff0000000000000),
        UINT64_C(0x7ff80000000000a1), UINT64_C(0x7ff00000000000a1),
    };
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    for (unsigned m = 0; m < FF_ARRAY_ELEMS(modes); m++) {
        if (fesetround(modes[m]))
            return 1;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(edges); i++) {
            sample(edges[i]);
            sample(edges[i] | (UINT64_C(1) << 63));
        }
        for (int k = -11520; k <= 11520; k++)
            sample(av_double2int(k / 16.0));
    }
    return ferror(stdout) != 0;
}
