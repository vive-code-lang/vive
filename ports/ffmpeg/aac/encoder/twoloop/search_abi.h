/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_SEARCH_H
#define VIVE_AAC_TWOLOOP_SEARCH_H
TL_LEAF(rate, uint64_t job, uint64_t *bitrate, uint64_t *rate, uint64_t *channels, uint64_t *cutoff)
{
    const AVCodecContext *avctx = tl_job(job)->avctx;
    *bitrate = avctx->bit_rate;
    *rate = avctx->sample_rate;
    *channels = avctx->ch_layout.nb_channels;
    *cutoff = avctx->cutoff;
    return true;
}
TL_LEAF(quality, uint64_t job, uint64_t *qscale, uint64_t *quality, uint64_t *alloc,
        uint64_t *stereo, uint64_t *pns, uint64_t *intensity)
{
    AACTwoLoop *j = tl_job(job);
    *qscale = !!(j->avctx->flags & AV_CODEC_FLAG_QSCALE);
    *quality = j->avctx->global_quality;
    *alloc = j->s->psy.bitres.alloc;
    *stereo = j->s->options.mid_side && j->s->cur_type == TYPE_CPE;
    *pns = j->s->options.pns;
    *intensity = j->s->options.intensity_stereo;
    return true;
}
TL_LEAF(set_cutoff, uint64_t job, uint64_t cutoff)
{
    tl_job(job)->s->psy.cutoff = cutoff;
    return true;
}
/* Each pass borrows the live scalefactors and window layout. The spectral
 * quantizer consumes separate coefficient buffers and the cached band cost. */
#define TL_RATE_VIEWS(j) \
    (uint8_t *)(j)->sce->sf_idx, sizeof((j)->sce->sf_idx), \
    (j)->sce->ics.group_len, sizeof((j)->sce->ics.group_len), \
    (j)->sce->ics.swb_sizes, (j)->sce->ics.num_swb, \
    (j)->sce->zeroes, sizeof((j)->sce->zeroes), \
    (j)->sce->can_pns, sizeof((j)->sce->can_pns), \
    (j)->sce->ics.num_windows, (j)->sce->ics.num_swb

TL_LEAF(rate_pass, uint64_t job, uint8_t *work, size_t length, uint64_t iteration,
        uint64_t upper, uint64_t lower, uint64_t *bits, uint64_t *dirty)
{
    AACTwoLoop *j = tl_job(job);
    return vive_aac_twoloop_rate(job, work, length, TL_RATE_VIEWS(j),
                                 iteration, upper, lower, HAVE_BIGENDIAN, bits, dirty);
}
TL_LEAF(measure_pass, uint64_t job, uint8_t *work, size_t length, uint64_t *bits)
{
    AACTwoLoop *j = tl_job(job);
    return vive_aac_twoloop_measure(job, work, length, TL_RATE_VIEWS(j), HAVE_BIGENDIAN, bits);
}
#undef TL_RATE_VIEWS

static void search_for_quantizers_twoloop(AVCodecContext *avctx, AACEncContext *s,
                                          SingleChannelElement *sce, const float lambda)
{
    AACTwoLoop job = { .avctx = avctx, .s = s, .sce = sce };
    uint32_t work[10][128] = {{0}};
    av_assert0(vive_aac_twoloop_search((uintptr_t)&job, (uint8_t *)work, sizeof(work),
                                       sce->ics.num_windows, sce->ics.num_swb,
                                       av_float2int(lambda), HAVE_BIGENDIAN));
}
#undef TL_LEAF
#endif
