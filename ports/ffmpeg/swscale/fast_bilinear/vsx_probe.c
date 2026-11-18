/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libswscale/swscale_internal.h"

int main(void)
{
    /* FFmpeg routes public widths below eight through the regular filter.
     * Exercise the installed VSX callback directly for those row sizes. */
    SwsContext *profile = sws_getContext(16, 4, AV_PIX_FMT_YUV444P, 32, 4,
                                        AV_PIX_FMT_YUV444P, SWS_FAST_BILINEAR,
                                        NULL, NULL, NULL);
    if (!profile) return 1;
    SwsInternal *workers = sws_internal(profile);
    if (!workers->hyscale_fast || !workers->hcscale_fast || workers->hyscale_fast == ff_hyscale_fast_c)
        return 2;
    int in, width, override, seed;
    while (scanf("%d%d%d%d", &in, &width, &override, &seed) == 4) {
        SwsContext *ctx = sws_getContext(in, 4, AV_PIX_FMT_YUV444P, width, 4,
                                         AV_PIX_FMT_YUV444P, SWS_FAST_BILINEAR,
                                         NULL, NULL, NULL);
        if (!ctx) return 1;
        SwsInternal *c = sws_internal(ctx);
        size_t slots = FFALIGN(width, 16) + 16;
        int16_t *r = av_malloc(slots * 3 * sizeof(*r));
        uint8_t *a = av_malloc(in + 16), *b = av_malloc(in + 16);
        if (!a || !b || !r) return 3;
        memset(r, 0xa3, slots * 3 * sizeof(*r));
        for (int i = 0; i < in + 16; i++) {
            a[i] = (i * (seed ? 233 : 77) + (i >> 2) * 55 + 29) & 255;
            b[i] = (i * 157 + (i >> 3) * seed + 91) & 255;
        }
        workers->hyscale_fast(c, r, width, a, in, override ? override : c->lumXInc);
        workers->hcscale_fast(c, r + slots, r + 2 * slots, width, a, b, in, override ? override : c->chrXInc);
        uint64_t bytes = slots * 3 * sizeof(*r);
        fwrite(&bytes, sizeof(bytes), 1, stdout);
        fwrite(r, 1, bytes, stdout);
        fflush(stdout);
        av_free(r); av_free(a); av_free(b);
        sws_freeContext(ctx);
    }
    sws_freeContext(profile);
    return 0;
}
