/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "psnr.h"

static uint64_t packed_sse_line(const uint8_t *a, const uint8_t *b, int width)
{
    size_t bytes = (size_t)width * sizeof(uint16_t);
    uint64_t score = 0;
    vive_psnr_packed16(a, bytes, b, bytes, &score);
    return score;
}

void ff_psnr_init_x86(PSNRDSPContext *dsp, int bpp)
{
    int flags = av_get_cpu_flags();
    if (EXTERNAL_SSE2(flags) && bpp > 8 && bpp <= 15)
        dsp->sse_line = packed_sse_line;
}
