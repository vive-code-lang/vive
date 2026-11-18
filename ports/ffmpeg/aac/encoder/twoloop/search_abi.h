/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_SEARCH_H
#define VIVE_AAC_TWOLOOP_SEARCH_H
bool ff_vive_aactl_rate(uint64_t job, uint64_t *bitrate, uint64_t *rate, uint64_t *channels,
                        uint64_t *cutoff)
{
    const AVCodecContext *avctx = tl_job(job)->avctx;
    *bitrate = avctx->bit_rate;
    *rate = avctx->sample_rate;
    *channels = avctx->ch_layout.nb_channels;
    *cutoff = avctx->cutoff;
    return true;
}
bool ff_vive_aactl_quality(uint64_t job, uint64_t *qscale, uint64_t *quality, uint64_t *alloc,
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
bool ff_vive_aactl_set_cutoff(uint64_t job, uint64_t cutoff)
{
    tl_job(job)->s->psy.cutoff = cutoff;
    return true;
}

static void search_for_quantizers_twoloop(AVCodecContext *avctx, AACEncContext *s,
                                          SingleChannelElement *sce, const float lambda)
{
    AACTwoLoop job = { .avctx = avctx, .s = s, .sce = sce };
    uint32_t work[10][128] = {{0}};
    _Static_assert(sizeof(*sce->sf_idx) == sizeof(uint32_t), "32-bit scalefactors required");
    av_assert0(vive_aac_twoloop_search((uintptr_t)&job, sce,
                                       (uint8_t *)work, sizeof(work),
                                       (uint8_t *)sce->sf_idx, sizeof(sce->sf_idx),
                                       sce->zeroes, sizeof(sce->zeroes),
                                       av_float2int(lambda), HAVE_BIGENDIAN));
}
#endif
