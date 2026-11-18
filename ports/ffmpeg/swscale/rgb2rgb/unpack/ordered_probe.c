/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libswscale/rgb2rgb.h"

#ifdef VIVE_UNPACK_DENY_ALLOC
void *ff_vive_unpack_deny_alloc(size_t n) { return NULL; }
#endif

typedef void Reader(uint8_t *, uint8_t *, uint8_t *, const uint8_t *, int, int, int, int, int);

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!strcmp(argv[1], "scalar")) av_force_cpu_flags(0);
#if ARCH_X86
    int flags = av_get_cpu_flags(), mmx = AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT;
    if (!strcmp(argv[1], "mmx")) av_force_cpu_flags(flags & mmx);
    if (!strcmp(argv[1], "sse2")) av_force_cpu_flags(flags & (mmx | AV_CPU_FLAG_SSE | AV_CPU_FLAG_SSE2));
    if (!strcmp(argv[1], "avx2")) av_force_cpu_flags(flags & ~(AV_CPU_FLAG_AVX512 | AV_CPU_FLAG_AVX512ICL));
#endif
    ff_sws_rgb2rgb_init();
    Reader *workers[] = {yuyvtoyuv420,uyvytoyuv420,yuyvtoyuv422,uyvytoyuv422};
    int kind, w, h, which, sign;
    while (scanf("%d%d%d%d%d", &kind, &w, &h, &which, &sign) == 5) {
        static _Alignas(64) uint8_t backing[16384];
        static const int offsets[][4] = {{3072,7680,10240,13056}, {3072,3080,10240,13056},
                                        {3072,7680,3064,13056}, {3072,7680,10240,3088},
                                        {3072,7680,10240,10248}, {3072,7680,7664,7688},
                                        {3072,3080,3064,3088}, {3072,3008,3120,3112}};
        int ss = 640, ys = 320, cs = 256, count = h >> (kind < 2);
        uint8_t *s = backing + offsets[which][0], *y = backing + offsets[which][1];
        uint8_t *u = backing + offsets[which][2], *v = backing + offsets[which][3];
        if (sign & 1) { s += ss * (h-1); ss = -ss; }
        if (sign & 2) { y += ys * (h-1); ys = -ys; }
        if ((sign & 4) && count) { u += cs*(count-1); v += cs*(count-1); cs = -cs; }
        for (int i = 0; i < sizeof(backing); i++) backing[i] = (uint8_t)(i*71 + (i>>4)*39 + 17);
        workers[kind](y,u,v,s,w,h,ys,cs,ss);
        uint64_t bytes = sizeof(backing);
        fwrite(&bytes, sizeof(bytes), 1, stdout);
        fwrite(backing, 1, bytes, stdout);
        fflush(stdout);
    }
    return 0;
}
