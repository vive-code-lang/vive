/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vpcc_pixel.h"

CFDataRef ff_videotoolbox_vpcc_extradata_create(AVCodecContext *c)
{
    const VP9SharedContext *s = c->priv_data;
    int chroma = vpcc_subsampling(c->sw_pix_fmt, c->chroma_sample_location);
    if (chroma < 0) return NULL;
    uint8_t *record = av_malloc(12);
    if (!record) return NULL;
    vive_vpcc_record(s->h.profile, c->level, s->h.bpp, chroma, c->color_range == AVCOL_RANGE_JPEG,
                     c->color_primaries, c->color_trc, c->colorspace, record, 12);
    CFDataRef extradata = CFDataCreate(kCFAllocatorDefault, record, 12);
    av_free(record);
    return extradata;
}
