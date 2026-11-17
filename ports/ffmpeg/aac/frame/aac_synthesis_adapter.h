/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_frame.h>

static AACDecContext *synth_context(uint64_t ref) { return (AACDecContext *)(uintptr_t)ref; }
static ChannelElement *synth_channel(uint64_t ref) { return (ChannelElement *)(uintptr_t)ref; }

bool ff_aac_synth_lookup(uint64_t ctx, uint64_t kind, uint64_t tag, uint64_t *channel, uint64_t *present,
                         uint64_t *predictor, uint64_t *ltp0, uint64_t *ltp1, uint64_t *tns0,
                         uint64_t *tns1, uint64_t *point)
{
    ChannelElement *c = synth_context(ctx)->che[kind][tag];
    *channel = (uintptr_t)c;
    *present = c && c->present;
    *predictor = *ltp0 = *ltp1 = *tns0 = *tns1 = *point = 0;
    if (*present) {
        *predictor = c->ch[0].ics.predictor_present;
        *ltp0 = c->ch[0].ics.ltp.present;
        *ltp1 = c->ch[1].ics.ltp.present;
        *tns0 = c->ch[0].tns.present;
        *tns1 = c->ch[1].tns.present;
        *point = c->coup.coupling_point;
    }
    return true;
}

bool ff_aac_synth_missing(uint64_t ctx, uint64_t kind, uint64_t tag)
{
    av_log(synth_context(ctx)->avctx, AV_LOG_VERBOSE, "ChannelElement %d.%d missing \n", (int)kind, (int)tag);
    return true;
}

bool ff_aac_synth_couple(uint64_t ctx, uint64_t channel, uint64_t kind, uint64_t tag, uint64_t point)
{
    AACDecContext *ac = synth_context(ctx);
    apply_channel_coupling(ac, synth_channel(channel), kind, tag, point,
                           point == AFTER_IMDCT ? ac->dsp.apply_independent_coupling : ac->dsp.apply_dependent_coupling);
    return true;
}

bool ff_aac_synth_predict(uint64_t ctx, uint64_t channel, uint64_t side)
{
    AACDecContext *ac = synth_context(ctx);
    ac->dsp.apply_ltp(ac, &synth_channel(channel)->ch[side]);
    return true;
}

bool ff_aac_synth_shape(uint64_t ctx, uint64_t channel, uint64_t side)
{
    SingleChannelElement *sce = &synth_channel(channel)->ch[side];
    synth_context(ctx)->dsp.apply_tns(sce->coeffs, &sce->tns, &sce->ics, 1);
    return true;
}

bool ff_aac_synth_window(uint64_t ctx, uint64_t channel, uint64_t side, uint64_t transform)
{
    AACDecContext *ac = synth_context(ctx);
    SingleChannelElement *sce = &synth_channel(channel)->ch[side];
    switch (transform) {
    case 0: ac->dsp.imdct_and_windowing(ac, sce); break;
    case 1: ac->dsp.imdct_and_windowing_960(ac, sce); break;
    case 2: ac->dsp.imdct_and_windowing_ld(ac, sce); break;
    case 3: ac->dsp.imdct_and_windowing_eld(ac, sce); break;
    }
    return true;
}

bool ff_aac_synth_update(uint64_t ctx, uint64_t channel, uint64_t side)
{
    AACDecContext *ac = synth_context(ctx);
    ac->dsp.update_ltp(ac, &synth_channel(channel)->ch[side]);
    return true;
}

bool ff_aac_synth_replicate(uint64_t ctx, uint64_t channel, uint64_t kind)
{
    AACDecContext *ac = synth_context(ctx);
    ChannelElement *c = synth_channel(channel);
    ac->proc.sbr_apply(ac, c, kind, c->ch[0].output, c->ch[1].output);
    return true;
}

bool ff_aac_synth_finish(uint64_t ctx, uint64_t channel, uint64_t kind, uint64_t samples)
{
    AACDecContext *ac = synth_context(ctx);
    ChannelElement *c = synth_channel(channel);
    ac->dsp.clip_output(ac, c, kind, samples);
    c->present = 0;
    return true;
}

static void spectral_to_sample(AACDecContext *ac, int samples)
{
    const MPEG4AudioConfig *m = &ac->oc[1].m4ac;
    vive_aac_frame_synthesize((uintptr_t)ac, m->object_type, m->frame_length_short, m->sbr > 0, samples);
}
