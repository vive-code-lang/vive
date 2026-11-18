/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "encoder_abi.h"

typedef struct {
    AACEncContext *s;
    SingleChannelElement *sce;
    float *audio;
} AACAnalysisWindow;

static AACAnalysisWindow *analysis(uint64_t job) { return (void *)(uintptr_t)job; }

bool ff_vive_aace_window_mul(uint64_t job, uint64_t dst, uint64_t src, uint64_t n,
                             uint64_t short_window, uint64_t shape, uint64_t reverse)
{
    AACAnalysisWindow *w = analysis(job);
    const float *window = short_window ? (shape ? ff_aac_kbd_short_128 : ff_sine_128)
                                      : (shape ? ff_aac_kbd_long_1024 : ff_sine_1024);
    if (reverse)
        w->s->fdsp->vector_fmul_reverse(w->sce->ret_buf + dst, w->audio + src, window, n);
    else
        w->s->fdsp->vector_fmul(w->sce->ret_buf + dst, w->audio + src, window, n);
    return true;
}

bool ff_vive_aace_window_copy(uint64_t job, uint64_t dst, uint64_t src, uint64_t n)
{
    AACAnalysisWindow *w = analysis(job);
    memcpy(w->sce->ret_buf + dst, w->audio + src, n * sizeof(float));
    return true;
}

bool ff_vive_aace_window_zero(uint64_t job, uint64_t dst, uint64_t n)
{
    memset(analysis(job)->sce->ret_buf + dst, 0, n * sizeof(float));
    return true;
}

bool ff_vive_aace_transform(uint64_t job, uint64_t short_window, uint64_t dst, uint64_t src)
{
    AACAnalysisWindow *w = analysis(job);
    if (short_window)
        w->s->mdct128_fn(w->s->mdct128, w->sce->coeffs + dst, w->sce->ret_buf + src, sizeof(float));
    else
        w->s->mdct1024_fn(w->s->mdct1024, w->sce->coeffs + dst, w->sce->ret_buf + src, sizeof(float));
    return true;
}

bool ff_vive_aace_commit_overlap(uint64_t job)
{
    AACAnalysisWindow *w = analysis(job);
    memcpy(w->audio, w->audio + 1024, 1024 * sizeof(*w->audio));
    memcpy(w->sce->pcoeffs, w->sce->coeffs, sizeof(w->sce->pcoeffs));
    return true;
}

static void apply_window_and_mdct(AACEncContext *s, SingleChannelElement *sce, float *audio)
{
    AACAnalysisWindow w = { s, sce, audio };
    av_assert0(vive_aace_window((uintptr_t)&w, sce->ics.window_sequence[0],
                                sce->ics.use_kb_window[0], sce->ics.use_kb_window[1]));
}

typedef struct { AACEncContext *s; const AVFrame *frame; } AACInputCopy;

bool ff_vive_aace_shift_plane(uint64_t job, uint64_t ch)
{
    float *plane = ((AACInputCopy *)(uintptr_t)job)->s->planar_samples[ch];
    memcpy(plane + 1024, plane + 2048, 1024 * sizeof(*plane));
    return true;
}

bool ff_vive_aace_input_copy(uint64_t job, uint64_t dst, uint64_t src, uint64_t n)
{
    AACInputCopy *input = (void *)(uintptr_t)job;
    memcpy(input->s->planar_samples[dst] + 2048, input->frame->extended_data[src], n * sizeof(float));
    return true;
}

bool ff_vive_aace_input_zero(uint64_t job, uint64_t dst, uint64_t at, uint64_t n)
{
    AACInputCopy *input = (void *)(uintptr_t)job;
    memset(input->s->planar_samples[dst] + at, 0, n * sizeof(float));
    return true;
}

static void copy_input_samples(AACEncContext *s, const AVFrame *frame)
{
    AACInputCopy w = { s, frame };
    av_assert0(vive_aace_copy_input((uintptr_t)&w, s->channels, !!frame, frame ? frame->nb_samples : 0,
                                    s->reorder_map, s->channels));
}

static void aac_context_clipping(SingleChannelElement *sce, FFPsyWindowInfo *wi, const float *overlap)
{
    uint64_t factor;
    av_assert0(vive_aace_clipping((const uint8_t *)overlap, 2048 * sizeof(float), sce->ics.num_windows,
                                  HAVE_BIGENDIAN, (uint8_t *)wi->clipping, sizeof(wi->clipping),
                                  sce->ics.window_clipping, sizeof(sce->ics.window_clipping), &factor));
    sce->ics.clip_avoidance_factor = av_int2float(factor);
}

static void avoid_clipping(AACEncContext *s, SingleChannelElement *sce)
{
    av_assert0(vive_aace_attenuate((uint8_t *)sce->coeffs, sizeof(sce->coeffs), sce->ics.swb_sizes,
                                   sce->ics.num_swb, sce->ics.num_windows, sce->ics.max_sfb,
                                   HAVE_BIGENDIAN, av_float2int(sce->ics.clip_avoidance_factor)));
}
