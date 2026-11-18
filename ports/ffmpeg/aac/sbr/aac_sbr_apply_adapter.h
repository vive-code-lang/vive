/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <aac_sbr_profile.h>

typedef struct FFViveSBRApply {
    AACDecContext *ac;
    SpectralBandReplication *s;
    INTFLOAT *channel[2];
} FFViveSBRApply;
static inline FFViveSBRApply *apply_frame(uint64_t handle)
{
    return (FFViveSBRApply *)(uintptr_t)handle;
}
SBR_HOST_OPERATION(apply_initial, uint64_t *id, uint64_t *downsample)
{
    const FFViveSBRApply *f = apply_frame(handle);
    *id = (int64_t)f->s->id_aac;
    *downsample = f->ac->oc[1].m4ac.ext_sample_rate < f->s->sample_rate;
    return true;
}
SBR_HOST_OPERATION(apply_state, uint64_t *start, uint64_t *ready)
{
    const SpectralBandReplication *s = apply_frame(handle)->s;
    *start = s->start; *ready = s->ready_for_dequant;
    return true;
}
SBR_HOST_OPERATION(apply_mismatch, uint64_t id, uint64_t configured)
{
    av_log(apply_frame(handle)->ac->avctx, id == TYPE_LFE ? AV_LOG_VERBOSE : AV_LOG_WARNING,
           "element type mismatch %d != %d\n", (int)id, (int)configured);
    return true;
}
SBR_HOST_ACTION(apply_unready)
{
    av_log(apply_frame(handle)->ac->avctx, AV_LOG_ERROR, "No quantized data read for sbr_dequant.\n");
    return true;
}
SBR_HOST_ACTION(apply_disable) { sbr_turnoff(apply_frame(handle)->s); return true; }
SBR_HOST_OPERATION(apply_pushed, uint64_t *pushed)
{
    *pushed = apply_frame(handle)->s->kx_and_m_pushed;
    return true;
}
SBR_HOST_ACTION(apply_geometry)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    s->kx[0] = s->kx[1]; s->m[0] = s->m[1];
    return true;
}
SBR_HOST_ACTION(apply_consume) { apply_frame(handle)->s->kx_and_m_pushed = 0; return true; }
SBR_HOST_OPERATION(apply_dequant, uint64_t id)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    sbr_dequant(s, id);
    s->ready_for_dequant = 0;
    return true;
}
SBR_HOST_OPERATION(apply_analysis, uint64_t channel)
{
    FFViveSBRApply *f = apply_frame(handle);
    SpectralBandReplication *s = f->s;
    SBRData *d = &s->data[channel];
    sbr_qmf_analysis(f->ac->fdsp, s->mdct_ana, s->mdct_ana_fn, &s->dsp,
                     f->channel[channel], d->analysis_filterbank_samples,
                     (INTFLOAT *)s->qmf_filter_scratch, d->W, d->Ypos);
    return true;
}
SBR_HOST_OPERATION(apply_low, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    SBRData *d = &s->data[channel];
    s->c.sbr_lf_gen(s, s->X_low, (const INTFLOAT (*)[32][32][2])d->W, d->Ypos);
    return true;
}
SBR_HOST_OPERATION(apply_flip, uint64_t channel)
{
    apply_frame(handle)->s->data[channel].Ypos ^= 1;
    return true;
}
SBR_HOST_ACTION(apply_inverse)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    s->c.sbr_hf_inverse_filter(&s->dsp, s->alpha0, s->alpha1, (const INTFLOAT (*)[40][2])s->X_low, s->k[0]);
    return true;
}
SBR_HOST_OPERATION(apply_chirp, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    sbr_chirp(s, &s->data[channel]);
    av_assert0(s->data[channel].bs_num_env > 0);
    return true;
}
SBR_HOST_OPERATION(apply_high, uint64_t channel)
{
    FFViveSBRApply *f = apply_frame(handle);
    SpectralBandReplication *s = f->s;
    SBRData *d = &s->data[channel];
    sbr_hf_gen(f->ac, s, s->X_high, (const INTFLOAT (*)[40][2])s->X_low,
               (const INTFLOAT (*)[2])s->alpha0, (const INTFLOAT (*)[2])s->alpha1,
               d->bw_array, d->t_env, d->bs_num_env);
    return true;
}
SBR_HOST_OPERATION(apply_map, uint64_t channel)
{
    FFViveSBRApply *f = apply_frame(handle);
    SBRData *d = &f->s->data[channel];
    return sbr_mapping(f->ac, f->s, d, d->e_a) == 0;
}
SBR_HOST_OPERATION(apply_estimate, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    sbr_env_estimate(s->e_curr, s->X_high, s, &s->data[channel]);
    return true;
}
SBR_HOST_OPERATION(apply_gain, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    SBRData *d = &s->data[channel];
    sbr_gain_calc(s, d, d->e_a);
    return true;
}
SBR_HOST_OPERATION(apply_assemble, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    SBRData *d = &s->data[channel];
    s->c.sbr_hf_assemble(d->Y[d->Ypos], (const INTFLOAT (*)[40][2])s->X_high, s, d, d->e_a);
    return true;
}
SBR_HOST_OPERATION(apply_mix, uint64_t channel)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    SBRData *d = &s->data[channel];
    s->c.sbr_x_gen(s, s->X[channel], (const INTFLOAT (*)[64][2])d->Y[1 - d->Ypos],
                   (const INTFLOAT (*)[64][2])d->Y[d->Ypos], (const INTFLOAT (*)[40][2])s->X_low, channel);
    return true;
}
SBR_HOST_OPERATION(apply_stereo, uint64_t *ps, uint64_t *started)
{
    FFViveSBRApply *f = apply_frame(handle);
    *ps = (int64_t)f->ac->oc[1].m4ac.ps;
    *started = f->s->ps.common.start;
    return true;
}
SBR_HOST_ACTION(apply_process_ps)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    AAC_RENAME(ff_ps_apply)(&s->ps, s->X[0], s->X[1], s->kx[1] + s->m[1]);
    return true;
}
SBR_HOST_ACTION(apply_mirror)
{
    SpectralBandReplication *s = apply_frame(handle)->s;
    memcpy(s->X[1], s->X[0], sizeof(s->X[0]));
    return true;
}
SBR_HOST_OPERATION(apply_synthesize, uint64_t channel, uint64_t downsample)
{
    FFViveSBRApply *f = apply_frame(handle);
    SpectralBandReplication *s = f->s;
    SBRData *d = &s->data[channel];
    sbr_qmf_synthesis(s->mdct, s->mdct_fn, &s->dsp, f->ac->fdsp,
                      f->channel[channel], s->X[channel], s->qmf_filter_scratch,
                      d->synthesis_filterbank_samples, &d->synthesis_filterbank_samples_offset, downsample);
    return true;
}
void AAC_RENAME(ff_aac_sbr_apply)(AACDecContext *ac, ChannelElement *che, int id, void *left, void *right)
{
    FFViveSBRApply f = { ac, get_sbr(che), { left, right } };
    SBR_ROOT(apply)((uintptr_t)&f, (int64_t)id);
}
