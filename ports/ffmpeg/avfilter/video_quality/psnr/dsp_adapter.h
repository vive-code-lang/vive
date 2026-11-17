/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "psnr.h"

static uint64_t vive_sse8_line(const uint8_t *a, const uint8_t *b, int width)
{
    uint64_t score = 0;
    vive_psnr_sse8(a, (size_t)width, b, (size_t)width, &score);
    return score;
}

static uint64_t vive_sse16_line(const uint8_t *a, const uint8_t *b, int width)
{
    size_t bytes = (size_t)width * sizeof(uint16_t);
    uint64_t score = 0;
    vive_psnr_sse16(a, bytes, b, bytes, HAVE_BIGENDIAN, &score);
    return score;
}

void ff_psnr_init(PSNRDSPContext *dsp, int bpp)
{
    uint64_t bytes;
    vive_psnr_line_bytes(bpp, &bytes);
    dsp->sse_line = bytes == 1 ? vive_sse8_line : vive_sse16_line;
#if ARCH_X86 && HAVE_X86ASM
    ff_psnr_init_x86(dsp, bpp);
#endif
}
