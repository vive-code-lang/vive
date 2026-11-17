/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <aac_sbr_profile.h>

typedef struct FFViveSBRAnalysis {
    FFViveSBRVectorDSP *vector;
    SBRDSPContext *dsp;
    AVTXContext *mdct;
    av_tx_fn transform;
    INTFLOAT *history, *z;
    INTFLOAT (*w)[32][2];
} FFViveSBRAnalysis;
static inline FFViveSBRAnalysis *analysis_bank(uint64_t h)
{ return (FFViveSBRAnalysis *)(uintptr_t)h; }

SBR_HOST_OPERATION(window_reverse, uint64_t slot)
{
    FFViveSBRAnalysis *a = analysis_bank(handle);
    a->vector->vector_fmul_reverse(a->z, sbr_qmf_window_ds, a->history + slot * 32, 320);
    return true;
}
SBR_HOST_ACTION(fold)
{
    FFViveSBRAnalysis *a = analysis_bank(handle);
    a->dsp->sum64x5(a->z);
    return true;
}
SBR_HOST_ACTION(pre_shuffle)
{
    FFViveSBRAnalysis *a = analysis_bank(handle);
    a->dsp->qmf_pre_shuffle(a->z);
    return true;
}
SBR_HOST_ACTION(analysis_mdct)
{
    FFViveSBRAnalysis *a = analysis_bank(handle);
    a->transform(a->mdct, a->z, a->z + 64, sizeof(INTFLOAT));
    return true;
}
SBR_HOST_OPERATION(post_shuffle, uint64_t slot)
{
    FFViveSBRAnalysis *a = analysis_bank(handle);
    a->dsp->qmf_post_shuffle(a->w[slot], a->z);
    return true;
}
#if USE_FIXED
bool SBR_HOST(clip_report)(uint64_t, uint64_t);
bool SBR_HOST(clip_report)(uint64_t value, uint64_t limit)
{
    av_log(NULL, AV_LOG_WARNING, (int)limit < 0 ?
           "sbr_qmf_analysis: value %09d too small, setting to %09d\n" :
           "sbr_qmf_analysis: value %09d too large, setting to %09d\n",
           (int)value, (int)limit);
    return true;
}
#endif

static void sbr_qmf_analysis(FFViveSBRVectorDSP *dsp, AVTXContext *mdct, av_tx_fn transform,
                             SBRDSPContext *sbrdsp, const INTFLOAT *in, INTFLOAT *history,
                             INTFLOAT z[320], INTFLOAT w[2][32][32][2], int bank)
{
    FFViveSBRAnalysis a = { dsp, sbrdsp, mdct, transform, history, z, w[bank] };
    SBR_ROOT(qmf_analysis)((uintptr_t)&a, (const uint8_t *)in, 1024 * sizeof(*in),
                           (uint8_t *)history, 1312 * sizeof(*history), (uint8_t *)z, 320 * sizeof(*z),
                           HAVE_BIGENDIAN);
}

typedef struct FFViveSBRSynthesis {
    FFViveSBRVectorDSP *vector;
    SBRDSPContext *dsp;
    AVTXContext *mdct;
    av_tx_fn transform;
    INTFLOAT *out, *history;
    INTFLOAT (*x)[38][64], (*work)[64];
    const INTFLOAT *window;
    int *offset;
} FFViveSBRSynthesis;
static inline FFViveSBRSynthesis *synthesis_bank(uint64_t h)
{ return (FFViveSBRSynthesis *)(uintptr_t)h; }

SBR_HOST_OPERATION(synth_offset, uint64_t value)
{
    *synthesis_bank(handle)->offset = value;
    return true;
}
SBR_HOST_OPERATION(negate_odd, uint64_t slot)
{
    FFViveSBRSynthesis *b = synthesis_bank(handle);
    b->dsp->neg_odd_64(b->x[1][slot]);
    return true;
}
SBR_HOST_OPERATION(synth_mdct, uint64_t slot, uint64_t component)
{
    FFViveSBRSynthesis *b = synthesis_bank(handle);
    b->transform(b->mdct, b->work[component], b->x[component][slot], sizeof(INTFLOAT));
    return true;
}
SBR_HOST_OPERATION(deinterleave, uint64_t offset, uint64_t downsample)
{
    FFViveSBRSynthesis *b = synthesis_bank(handle);
    if (downsample)
        b->dsp->qmf_deint_neg(b->history + offset, b->work[0]);
    else
        b->dsp->qmf_deint_bfly(b->history + offset, b->work[1], b->work[0]);
    return true;
}
SBR_HOST_OPERATION(first_window, uint64_t target, uint64_t source, uint64_t count)
{
    FFViveSBRSynthesis *b = synthesis_bank(handle);
    b->vector->vector_fmul(b->out + target, b->history + source, b->window, count);
    return true;
}
SBR_HOST_OPERATION(add_window, uint64_t target, uint64_t source, uint64_t window, uint64_t count)
{
    FFViveSBRSynthesis *b = synthesis_bank(handle);
    b->vector->vector_fmul_add(b->out + target, b->history + source, b->window + window, b->out + target, count);
    return true;
}
static void sbr_qmf_synthesis(AVTXContext *mdct, av_tx_fn transform, SBRDSPContext *sbrdsp,
                              FFViveSBRVectorDSP *dsp, INTFLOAT *out, INTFLOAT x[2][38][64],
                              INTFLOAT work[2][64], INTFLOAT *history, int *offset, unsigned div)
{
    FFViveSBRSynthesis b = { dsp, sbrdsp, mdct, transform, out, history, x, work,
                             div ? sbr_qmf_window_ds : sbr_qmf_window_us, offset };
    SBR_ROOT(qmf_synthesis)((uintptr_t)&b, (uint8_t *)x, 2 * sizeof(*x),
                            (uint8_t *)history, SBR_SYNTHESIS_BUF_SIZE * sizeof(*history),
                            (int64_t)*offset, div, HAVE_BIGENDIAN);
}

static int sbr_lf_gen(SpectralBandReplication *s, INTFLOAT low[32][40][2],
                      const INTFLOAT w[2][32][32][2], int bank)
{
    return vive_aac_sbr_lowband((uint8_t *)low, 32 * sizeof(*low), (const uint8_t *)w, 2 * sizeof(*w),
                                bank, s->kx[0], s->kx[1]) ? 0 : -1;
}

typedef struct FFViveSBRHighBand {
    SBRDSPContext *dsp;
    INTFLOAT (*high)[40][2];
    const INTFLOAT (*low)[40][2], (*alpha0)[2], (*alpha1)[2], *width;
} FFViveSBRHighBand;
SBR_HOST_OPERATION(hf_band, uint64_t target, uint64_t source, uint64_t gain,
                   uint64_t begin, uint64_t end)
{
    FFViveSBRHighBand *h = (FFViveSBRHighBand *)(uintptr_t)handle;
    h->dsp->hf_gen(h->high[target] + ENVELOPE_ADJUSTMENT_OFFSET,
                   h->low[source] + ENVELOPE_ADJUSTMENT_OFFSET,
                   h->alpha0[source], h->alpha1[source], h->width[gain], begin, end);
    return true;
}
static int sbr_hf_gen(AACDecContext *ac, SpectralBandReplication *s,
                      INTFLOAT high[64][40][2], const INTFLOAT low[32][40][2],
                      const INTFLOAT (*alpha0)[2], const INTFLOAT (*alpha1)[2],
                      const INTFLOAT bw[5], const uint8_t *env, int count)
{
    FFViveSBRHighBand h = { &s->dsp, high, low, alpha0, alpha1, bw };
    uint64_t status, missing;
    SBR_ROOT(highband)((uintptr_t)&h, (uint8_t *)high, 64 * sizeof(*high),
                       s->patch_num_subbands, sizeof(s->patch_num_subbands),
                       s->patch_start_subband, sizeof(s->patch_start_subband),
                       (const uint8_t *)s->f_tablenoise, sizeof(s->f_tablenoise),
                       s->num_patches, s->n_q, s->kx[1], s->m[1],
                       2 * env[0], 2 * env[count], HAVE_BIGENDIAN, &status, &missing);
    if (status)
        av_log(ac->avctx, AV_LOG_ERROR, "ERROR : no subband found for frequency %d\n", (int)missing);
    return status ? -1 : 0;
}

static int sbr_x_gen(SpectralBandReplication *s, INTFLOAT x[2][38][64],
                     const INTFLOAT prev[38][64][2], const INTFLOAT next[38][64][2],
                     const INTFLOAT low[32][40][2], int ch)
{
    return vive_aac_sbr_planes((uint8_t *)x, 2 * sizeof(*x), (const uint8_t *)prev, 38 * sizeof(*prev),
                               (const uint8_t *)next, 38 * sizeof(*next), (const uint8_t *)low, 32 * sizeof(*low),
                               s->data[ch].t_env_num_env_old, s->kx[0], s->m[0], s->kx[1], s->m[1]) ? 0 : -1;
}
