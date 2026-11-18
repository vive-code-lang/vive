/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare against the MMXEXT transform FFmpeg registers on x86. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/x86/snowdsp.c"
#include "snow_inverse.h"

static uint32_t state = 0xce51ef1d;
static int16_t noise(unsigned mode, unsigned pos)
{
    static const int16_t edge[] = { INT16_MIN, INT16_MIN+1, -16385, -16384, -1, 0, 1,
                                    16383, 16384, INT16_MAX-1, INT16_MAX };
    state ^= state << 13; state ^= state >> 17; state ^= state << 5;
    if (mode == 0) return (int16_t)state;
    if (mode == 1) return edge[(pos + (state & 3)) % (sizeof(edge)/sizeof(*edge))];
    if (mode == 2) return pos & 1 ? INT16_MAX : INT16_MIN;
    return (int16_t)((state & 255) - 128);
}

enum { LANES = 1056, BORDER = 8 };
typedef struct Rows { _Alignas(16) int16_t samples[6][LANES]; } Rows;

static int compare(const Rows *stock, const Rows *vive, int rows, unsigned width, unsigned trial,
                   const char *axis)
{
    for (int row = 0; row < rows; row++)
        for (int i = 0; i < LANES; i++)
            if (stock->samples[row][i] != vive->samples[row][i]) {
                fprintf(stderr,"%s width %u trial %u row %d lane %d: stock %d, checked %d\n",
                        axis,width,trial,row,i-BORDER,stock->samples[row][i],vive->samples[row][i]);
                return 1;
            }
    return 0;
}

int main(void)
{
    Rows input, stock, vive;
    unsigned cases = 0;
    for (unsigned trial = 0; trial < 32; trial++)
        for (unsigned k = 2; k <= 261; k++) {
            unsigned w = k < 260 ? k : k == 260 ? 512 : 1023;
            for (unsigned j = 0; j < 6; j++)
                for (unsigned i = 0; i < LANES; i++)
                    input.samples[j][i] = noise(trial % 4,i+j);
            stock = vive = input;
#define P(arr,j) ((arr).samples[j] + BORDER)
#define V(j) (uint8_t *)P(vive,j), (size_t)w * sizeof(int16_t)
            ff_snow_horizontal_compose97i_mmx(P(stock,0),P(stock,1),w);
            __asm__ volatile("emms" ::: "memory");
            if (!vive_snow_inverse_packed_row(V(0),V(1),w,0) ||
                compare(&stock,&vive,2,w,trial,"horizontal")) return 1;
            stock = vive = input;
            ff_snow_vertical_compose97i_mmx(P(stock,0),P(stock,1),P(stock,2),P(stock,3),P(stock,4),P(stock,5),w);
            __asm__ volatile("emms" ::: "memory");
            if (!vive_snow_inverse_packed_vertical(V(0),V(5),V(1),V(2),V(3),V(4),w,0) ||
                compare(&stock,&vive,6,w,trial,"vertical")) return 1;
            cases++;
        }
    printf("%u stock MMXEXT horizontal rows and %u vertical six-row groups matched, including scratch and canaries\n",cases,cases);
    return 0;
}
