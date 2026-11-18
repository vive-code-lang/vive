/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_THRESHOLDS_ABI_H
#define VIVE_AAC_TWOLOOP_THRESHOLDS_ABI_H
/* Called with the same FFmpeg DSP implementation and costs used by the search. */
bool ff_vive_aactl_prepare_search(uint64_t job)
{
    AACTwoLoop *j = tl_job(job);
    j->s->aacdsp.abs_pow34(j->s->scoefs, j->sce->coeffs, 1024);
    ff_quantize_band_cost_cache_init(j->s);
    return true;
}
bool ff_vive_aactl_window_peak(uint64_t job, uint64_t start, uint64_t group, uint64_t width,
                               uint64_t *bits)
{
    const float *v = tl_job(job)->s->scoefs + start;
    return vive_aac_twoloop_peak((const uint8_t *)v, ((group - 1) * 128 + width) * sizeof(*v),
                                 group, width, HAVE_BIGENDIAN, bits);
}
bool ff_vive_aactl_window_form(uint64_t job, uint64_t start, uint64_t group, uint64_t width,
                               uint64_t threshold, uint64_t slope, uint64_t *bits)
{
    const float *v = tl_job(job)->sce->coeffs + start;
    return vive_aac_twoloop_form((const uint8_t *)v, ((group - 1) * 128 + width) * sizeof(*v),
                                 group, width, threshold, slope, HAVE_BIGENDIAN, bits);
}
#endif
