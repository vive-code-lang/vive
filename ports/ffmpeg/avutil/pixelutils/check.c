/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixelutils.h"

static av_pixelutils_sad_fn observed[64];
static unsigned count;
static int identity(av_pixelutils_sad_fn fn)
{
    if (!fn) return -1;
    for (unsigned i = 0; i < count; i++) if (observed[i] == fn) return i;
    observed[count] = fn;
    return count++;
}

static void log_message(void *ctx, int level, const char *format, va_list ap)
{
    printf("diagnostic %d ", level);
    vprintf(format, ap);
}

int main(void)
{
    const int actual = av_get_cpu_flags();
    const int masks[] = {0, actual & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT),
        actual & (AV_CPU_FLAG_MMX | AV_CPU_FLAG_MMXEXT | AV_CPU_FLAG_SSE2),
        actual & ~AV_CPU_FLAG_AVX2, actual};
    uint8_t *a = av_malloc(8192), *b = av_malloc(8192);
    for (size_t i = 0; i < 8192; i++) {
        a[i] = (uint8_t)((i * 29 + 103) ^ (i / 5));
        b[i] = (uint8_t)((i * 67 + 13) ^ (i * i));
    }
    av_log_set_callback(log_message);
    printf("available %d\n", av_pixelutils_get_sad_fn(3,3,0,NULL) != NULL);
    av_log_set_callback(av_log_default_callback);
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned m = 0; m < sizeof(masks)/sizeof(*masks); m++) {
        av_force_cpu_flags(masks[m]);
        for (int w = -1; w < 8; w++)
            for (int h = -1; h < 8; h++)
                for (int align = -1; align <= 4; align++) {
                    av_pixelutils_sad_fn fn = av_pixelutils_get_sad_fn(w,h,align,NULL);
                    printf("selector %u %d %d %d %d\n",m,w,h,align,identity(fn));
                    if (!fn) continue;
                    for (int variant = 0; variant < 12; variant++) {
                        ptrdiff_t p = align >= 1 ? 64 : 35, q = align == 2 ? 64 : 39;
                        if ((variant & 3) == 0) p = 0;
                        if ((variant & 3) == 1) q = 0;
                        if (variant & 2) p = -p;
                        if (variant & 4) q = -q;
                        const uint8_t *left = a + 3072 + (align == 0);
                        const uint8_t *right = (variant >= 8 ? a : b) + 3072 + (align != 2);
                        int value = fn(left,p,right,q);
                        unsigned truth = 0, side = 1u << w;
                        for (unsigned y = 0; y < side; y++)
                            for (unsigned x = 0; x < side; x++)
                                truth += abs((int)left[(ptrdiff_t)y*p+x] - right[(ptrdiff_t)y*q+x]);
                        if ((unsigned)value != truth) return 2;
                        printf("sum %d\n",value);
                    }
                }
    }
    av_force_cpu_flags(-1);
    av_free(a); av_free(b);
    return 0;
}
