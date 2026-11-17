/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

int sws_selection_observe(SwsInternal *);

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    SwsContext *warm = sws_getContext(16, 16, AV_PIX_FMT_RGB24, 16, 16, AV_PIX_FMT_YUV420P,
                                      SWS_POINT, NULL, NULL, NULL);
    if (!warm) return 2;
    sws_freeContext(warm);
    SwsContext *s = sws_alloc_context();
    SwsInternal *c = sws_internal(s);
    const AVPixFmtDescriptor *src = NULL;
    struct Policy { int flags, dither, w, h, full_chroma; };
    const struct Policy policies[] = {
        {SWS_BILINEAR, SWS_DITHER_AUTO, 16, 16, 0}, {SWS_POINT, SWS_DITHER_NONE, 17, 16, 0},
        {SWS_FAST_BILINEAR, SWS_DITHER_BAYER, 16, 18, 1}, {SWS_BICUBIC, SWS_DITHER_ED, 17, 17, 0},
        {SWS_BILINEAR | SWS_ACCURATE_RND, SWS_DITHER_AUTO, 16, 16, 0},
        {SWS_POINT | SWS_BITEXACT, SWS_DITHER_X_DITHER, 16, 16, 0},
    };
    while ((src = av_pix_fmt_desc_next(src))) {
        enum AVPixelFormat sf = av_pix_fmt_desc_get_id(src);
        if (!sws_isSupportedInput(sf)) continue;
        const AVPixFmtDescriptor *dst = NULL;
        while ((dst = av_pix_fmt_desc_next(dst))) {
            enum AVPixelFormat df = av_pix_fmt_desc_get_id(dst);
            if (!sws_isSupportedOutput(df)) continue;
            /* Context construction stages other Bayer conversions. This
             * private direct selector only admits these Bayer destinations. */
            if (isBayer(sf) && !(isBayer(df) || df == AV_PIX_FMT_RGB24 ||
                                 df == AV_PIX_FMT_RGB48 || df == AV_PIX_FMT_YUV420P)) continue;
            for (int i = 0; i < FF_ARRAY_ELEMS(policies); i++) {
                const struct Policy *p = &policies[i];
                s->src_format = sf; s->dst_format = df;
                s->src_w = s->dst_w = p->w; s->src_h = s->dst_h = p->h;
                s->flags = p->flags; s->dither = p->dither;
                c->chrSrcHSubSample = p->full_chroma ? 0 : src->log2_chroma_w;
                c->chrDstHSubSample = dst->log2_chroma_w;
                c->chrSrcVSubSample = src->log2_chroma_h; c->chrDstVSubSample = dst->log2_chroma_h;
                c->srcFormatBpp = av_get_bits_per_pixel(src);
                c->dstFormatBpp = av_get_bits_per_pixel(dst);
                int selected = sws_selection_observe(c);
                const uint16_t entry[] = {sf, df, i, selected, c->dst_slice_align};
                fwrite(entry, sizeof(entry), 1, stdout);
            }
        }
    }
    sws_freeContext(s);
    return 0;
}
