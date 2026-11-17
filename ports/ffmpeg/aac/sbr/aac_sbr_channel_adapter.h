/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <aac_sbr_profile.h>

typedef struct FFViveSBRInit {
    ChannelElement **out;
    ExtChannelElement *allocation;
} FFViveSBRInit;

static inline SpectralBandReplication *channel_sbr(uint64_t handle)
{
    return (SpectralBandReplication *)(uintptr_t)handle;
}
SBR_HOST_ACTION(reserve)
{
    FFViveSBRInit *init = (FFViveSBRInit *)(uintptr_t)handle;
    init->allocation = av_mallocz(sizeof(*init->allocation));
    return init->allocation != NULL;
}
SBR_HOST_OPERATION(bind, uint64_t id, uint64_t *out)
{
    FFViveSBRInit *init = (FFViveSBRInit *)(uintptr_t)handle;
    ExtChannelElement *ext = init->allocation;
    SpectralBandReplication *s = &ext->sbr;
    *init->out = &ext->ch;
    ext->ch.ch[0].AAC_RENAME(predictor_state) = ext->predictor_state[0];
    ext->ch.ch[1].AAC_RENAME(predictor_state) = ext->predictor_state[1];
    s->kx[0] = s->kx[1];
    s->id_aac = id;
    *out = (uintptr_t)s;
    return true;
}
SBR_HOST_OPERATION(mode_fields, uint64_t start, uint64_t usac, uint64_t ready,
                   uint64_t kx, uint64_t span)
{
    SpectralBandReplication *s = channel_sbr(handle);
    s->start = start;
    s->usac = usac;
    s->ready_for_dequant = ready;
    s->kx[1] = kx;
    s->m[1] = span;
    return true;
}
SBR_HOST_OPERATION(first_attack, uint64_t channel, uint64_t value)
{
    channel_sbr(handle)->data[channel].e_a[1] = (int)value;
    return true;
}
SBR_HOST_OPERATION(empty_spectrum, uint64_t fill)
{
    SpectrumParameters *p = &channel_sbr(handle)->spectrum_params;
    memset(p, fill, sizeof(*p));
    return true;
}
SBR_HOST_OPERATION(history_offset, uint64_t channel, uint64_t value)
{
    channel_sbr(handle)->data[channel].synthesis_filterbank_samples_offset = value;
    return true;
}
SBR_HOST_OPERATION(make_transform, uint64_t analysis, uint64_t scale_bits, uint64_t *status)
{
    SpectralBandReplication *s = channel_sbr(handle);
    uint32_t raw = scale_bits;
    float scale;
    memcpy(&scale, &raw, sizeof(scale));
    *status = (int64_t)av_tx_init(analysis ? &s->mdct_ana : &s->mdct,
                                  analysis ? &s->mdct_ana_fn : &s->mdct_fn,
                                  USE_FIXED ? AV_TX_INT32_MDCT : AV_TX_FLOAT_MDCT,
                                  1, 64, &scale, 0);
    return true;
}
SBR_HOST_ACTION(init_ps) { AAC_RENAME(ff_ps_ctx_init)(&channel_sbr(handle)->ps); return true; }
SBR_HOST_ACTION(init_dsp) { AAC_RENAME(ff_sbrdsp_init)(&channel_sbr(handle)->dsp); return true; }
SBR_HOST_ACTION(bind_functions) { aacsbr_func_ptr_init(&channel_sbr(handle)->c); return true; }
SBR_HOST_OPERATION(drop_transform, uint64_t analysis)
{
    SpectralBandReplication *s = channel_sbr(handle);
    av_tx_uninit(analysis ? &s->mdct_ana : &s->mdct);
    return true;
}
static void sbr_turnoff(SpectralBandReplication *s)
{
    SBR_ROOT(turnoff)((uintptr_t)s);
}
av_cold int AAC_RENAME(ff_aac_sbr_ctx_alloc_init)(AACDecContext *ac, ChannelElement **ch, int id)
{
    FFViveSBRInit init = { .out = ch };
    uint64_t status;
    SBR_ROOT(new)((uintptr_t)&init, id, SBR_SYNTHESIS_BUF_SIZE, (int64_t)AVERROR(ENOMEM), &status);
    return (int)status;
}
av_cold void AAC_RENAME(ff_aac_sbr_ctx_close)(ChannelElement *ch)
{
    SBR_ROOT(close)((uintptr_t)get_sbr(ch));
}
