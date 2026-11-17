/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/half2float.h"
#include "libavutil/float2half.h"

int main(void)
{
    Half2FloatTables up;
    Float2HalfTables down;
    memset(&up, 0xa5, sizeof(up));
    memset(&down, 0x5a, sizeof(down));
    ff_init_half2float_tables(&up);
    ff_init_float2half_tables(&down);
    fwrite(&up, sizeof(up), 1, stdout);
    fwrite(&down, sizeof(down), 1, stdout);
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned i = 0; i < sizeof(modes) / sizeof(*modes); i++) {
        if (fesetround(modes[i])) return 2;
        feclearexcept(FE_ALL_EXCEPT);
        for (unsigned h = 0; h < 65536; h++) {
            uint32_t f = half2float(h, &up);
            uint16_t q = float2half(f, &down);
            /* The source headers let the driver compose these conversions. A
             * separate observation materializes the binary32 interchange bits. */
            volatile uint32_t observed = f;
            uint16_t materialized = float2half(observed, &down);
            fwrite(&f, sizeof(f), 1, stdout);
            fwrite(&q, sizeof(q), 1, stdout);
            fwrite(&materialized, sizeof(materialized), 1, stdout);
        }
        uint32_t state = 0x9e3779b9;
        for (unsigned exponent = 0; exponent < 512; exponent++) {
            static const uint32_t edges[] = {0, 1, 0xfff, 0x1000, 0x1001, 0x1fff,
                                             0x2000, 0x7fc000, 0x7fffff};
            for (int i = 0; i < 128; i++) {
                state = state * 1664525u + 1013904223u;
                uint32_t bits = (exponent << 23) | (i < sizeof(edges) / sizeof(*edges) ? edges[i] : state & 0x7fffff);
                uint16_t q = float2half(bits, &down);
                fwrite(&q, sizeof(q), 1, stdout);
            }
        }
        int flags = fetestexcept(FE_ALL_EXCEPT);
        fwrite(&flags, sizeof(flags), 1, stdout);
    }
    return 0;
}
