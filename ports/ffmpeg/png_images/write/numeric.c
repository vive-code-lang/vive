/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <value-results/vive_png_writer_primaries.h>
#include <value-results/vive_png_writer_mastering.h>
#include <value-results/vive_png_writer_gamma.h>

#pragma STDC FENV_ACCESS ON

/* Compare the payload bytes produced by pngenc's AVRational -> double ->
 * lrint sequence under the caller's active rounding mode. */
static uint32_t be32(const uint8_t *p)
{
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static unsigned be16(const uint8_t *p)
{
    return p[0] << 8 | p[1];
}

static long scaled(const int32_t q[2], int scale)
{
    volatile double ratio = (double)q[0] / q[1];
    return lrint(ratio * scale);
}

int main(void)
{
    static const int modes[] = { FE_TONEAREST, FE_TOWARDZERO, FE_DOWNWARD, FE_UPWARD };
    const uint16_t endian = 1;
    const int little = *(const uint8_t *)&endian;
    uint8_t data[128];
    int calls = 0;
    for (size_t m = 0; m < sizeof(modes)/sizeof(modes[0]); m++) {
        if (fesetround(modes[m])) return 2;
        for (int t = 0; t < 23; t++) {
            int32_t pairs[10][2];
            for (int j = 0; j < 10; j++) {
                pairs[j][0] = (t - 6) * 31 + 19 * j;
                pairs[j][1] = 97 + t * 7 + j;
            }
            if (!vive_png_writer_primaries((const uint8_t *)pairs, sizeof(pairs), data, sizeof(data), little).ok)
                return 1;
            for (int j = 0; j < 8; j++)
                if (be32(data+8+j*4) != (uint32_t)scaled(pairs[j],100000)) return 1;
            if (!vive_png_writer_mastering((const uint8_t *)pairs, sizeof(pairs), data, sizeof(data), little, 0, 6).ok)
                return 1;
            static const unsigned kept[] = {0,2,4,5};
            for (int j = 0; j < 4; j++)
                if (be16(data+8+j*2) != (uint16_t)scaled(pairs[kept[j]],50000)) return 1;
            if (be32(data+16) != 0x00060000) return 1;
            for (int j = 6; j < 8; j++)
                if (be16(data+8+j*2) != (uint16_t)scaled(pairs[j],50000)) return 1;
            for (int j = 8; j < 10; j++)
                if (be32(data+24+(j-8)*4) != (uint32_t)scaled(pairs[j],10000)) return 1;
            volatile double gamma = 0.65 + t*0.17;
            double exponent = gamma;
            uint64_t bits;
            memcpy(&bits, &exponent, sizeof(bits));
            if (!vive_png_writer_gamma(data,sizeof(data),bits).ok ||
                be32(data+8) != (uint32_t)lrint((1.0/gamma)*100000)) return 1;
            calls += 3;
        }
    }
    printf("%d color payloads matched in four rounding modes\n", calls);
    return 0;
}
