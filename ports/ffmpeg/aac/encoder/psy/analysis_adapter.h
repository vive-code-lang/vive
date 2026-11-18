/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PSY_ANALYSIS_ADAPTER_H
#define VIVE_AAC_PSY_ANALYSIS_ADAPTER_H
#include "vive_aac_psy.h"
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"

typedef struct ViveAACAnalysis {
    FFPsyContext *ctx;
    AacPsyContext *pctx;
    AacPsyChannel *pch;
    const FFPsyWindowInfo *wi;
    const uint8_t *sizes;
    const float *coefs;
    AacPsyCoeffs *coeffs;
    int num_bands, channel;
    float spread[128];
} ViveAACAnalysis;

typedef struct ViveAACPsyGroup {
    FFPsyContext *ctx;
    int first;
    const float **coefs;
    const FFPsyWindowInfo *wi;
    ViveAACAnalysis channel;
} ViveAACPsyGroup;

#define PSY_A(name, ...) bool ff_vive_apsya_##name(__VA_ARGS__); bool ff_vive_apsya_##name(__VA_ARGS__)
#define PSY_T(name, ...) bool ff_vive_apsyt_##name(__VA_ARGS__); bool ff_vive_apsyt_##name(__VA_ARGS__)
#define AJOB ((ViveAACAnalysis *)(uintptr_t)job)
#define ABAND ((AacPsyBand *)(uintptr_t)band)
#define BITS(value) av_float2int(value)
#define REAL(value) av_int2float((uint32_t)(value))

PSY_A(group, uint64_t group, uint64_t *count)
{
    ViveAACPsyGroup *g = (void *)(uintptr_t)group;
    *count = ff_psy_find_group(g->ctx, g->first)->num_ch;
    return true;
}
PSY_A(select, uint64_t group, uint64_t index, uint64_t *job)
{
    ViveAACPsyGroup *g = (void *)(uintptr_t)group;
    ViveAACAnalysis *a = &g->channel;
    AacPsyContext *p = g->ctx->model_priv_data;
    *a = (ViveAACAnalysis){ .ctx=g->ctx, .pctx=p, .pch=&p->ch[g->first+index],
                            .wi=&g->wi[index], .coefs=g->coefs[index], .channel=g->first+index };
    const int short_window = a->wi->num_windows == 8;
    a->sizes = g->ctx->bands[short_window];
    a->coeffs = p->psy_coef[short_window];
    a->num_bands = g->ctx->num_bands[short_window];
    *job = (uintptr_t)a;
    return true;
}
PSY_A(frame, uint64_t job, uint64_t *windows, uint64_t *bands, uint64_t *previous, uint64_t *current)
{
    *windows=AJOB->wi->num_windows; *bands=AJOB->num_bands;
    *previous=AJOB->wi->window_type[1]; *current=AJOB->wi->window_type[0];
    return true;
}
PSY_A(coding, uint64_t job, uint64_t *bitrate, uint64_t *rate, uint64_t *channels,
      uint64_t *cutoff, uint64_t *qscale, uint64_t *quality, uint64_t *per_channel)
{
    AVCodecContext *a=AJOB->ctx->avctx;
    *bitrate=a->bit_rate; *rate=a->sample_rate; *channels=a->ch_layout.nb_channels;
    *cutoff=AJOB->ctx->cutoff; *qscale=!!(a->flags & AV_CODEC_FLAG_QSCALE);
    *quality=(uint32_t)a->global_quality; *per_channel=AJOB->pctx->chan_bitrate;
    return true;
}
PSY_A(reservoir, uint64_t job, uint64_t *bits, uint64_t *size, uint64_t *previous,
      uint64_t *low, uint64_t *high)
{
    *bits=(uint32_t)AJOB->ctx->bitres.bits; *size=AJOB->ctx->bitres.size;
    *previous=BITS(AJOB->pctx->pe.previous); *low=BITS(AJOB->pctx->pe.min); *high=BITS(AJOB->pctx->pe.max);
    return true;
}
PSY_A(minmax, uint64_t job, uint64_t low, uint64_t high)
{
    AJOB->pctx->pe.min=REAL(low); AJOB->pctx->pe.max=REAL(high); return true;
}
PSY_A(entropy, uint64_t job, uint64_t pe)
{
    AJOB->ctx->ch[AJOB->channel].entropy=REAL(pe); return true;
}
PSY_A(alloc, uint64_t job, uint64_t previous, uint64_t alloc)
{
    AJOB->pctx->pe.previous=REAL(previous); AJOB->ctx->bitres.alloc=(int32_t)alloc; return true;
}
PSY_A(band, uint64_t job, uint64_t i, uint64_t *band)
{
    *band=(uintptr_t)&AJOB->pch->band[i]; return true;
}
PSY_A(coeffs, uint64_t job, uint64_t g, uint64_t *ath, uint64_t *snr,
      uint64_t *lo, uint64_t *hi, uint64_t *el, uint64_t *eh)
{
    const AacPsyCoeffs *c=&AJOB->coeffs[g];
    *ath=BITS(c->ath); *snr=BITS(c->min_snr);
    *lo=BITS(c->spread_low[0]); *hi=BITS(c->spread_hi[0]);
    *el=BITS(c->spread_low[1]); *eh=BITS(c->spread_hi[1]); return true;
}
PSY_A(set_snr, uint64_t job, uint64_t g, uint64_t value)
{
    AJOB->coeffs[g].min_snr=REAL(value); return true;
}
PSY_A(state, uint64_t band, uint64_t *energy, uint64_t *threshold, uint64_t *pe,
      uint64_t *constant, uint64_t *active, uint64_t *avoid, uint64_t *norm)
{
    *energy=BITS(ABAND->energy); *threshold=BITS(ABAND->thr); *pe=BITS(ABAND->pe);
    *constant=BITS(ABAND->pe_const); *active=BITS(ABAND->active_lines);
    *avoid=ABAND->avoid_holes; *norm=BITS(ABAND->norm_fac); return true;
}
PSY_A(thr, uint64_t band, uint64_t v) { ABAND->thr=REAL(v); return true; }
PSY_A(quiet, uint64_t band, uint64_t v) { ABAND->thr_quiet=REAL(v); return true; }
PSY_A(previous, uint64_t job, uint64_t i, uint64_t *thr) { *thr=BITS(AJOB->pch->prev_band[i].thr_quiet); return true; }
PSY_A(holes, uint64_t band, uint64_t v) { ABAND->avoid_holes=v; return true; }
PSY_A(norm, uint64_t band, uint64_t v) { ABAND->norm_fac=REAL(v); return true; }
PSY_A(spread, uint64_t job, uint64_t i, uint64_t *v) { *v=BITS(AJOB->spread[i]); return true; }
PSY_A(store_spread, uint64_t job, uint64_t i, uint64_t v) { AJOB->spread[i]=REAL(v); return true; }
PSY_A(width, uint64_t job, uint64_t i, uint64_t *v) { *v=AJOB->sizes[i]; return true; }
PSY_A(publish, uint64_t job, uint64_t i, uint64_t threshold, uint64_t energy, uint64_t spread, uint64_t bits)
{
    FFPsyBand *b=&AJOB->ctx->ch[AJOB->channel].psy_bands[i];
    b->threshold=REAL(threshold); b->energy=REAL(energy); b->spread=REAL(spread); b->bits=(int32_t)bits;
    return true;
}
PSY_A(advance, uint64_t job)
{
    memcpy(AJOB->pch->prev_band,AJOB->pch->band,sizeof(AJOB->pch->band)); return true;
}
PSY_T(stats, uint64_t band, uint64_t *e, uint64_t *thr, uint64_t *lines, uint64_t *avoid)
{
    *e=BITS(ABAND->energy); *thr=BITS(ABAND->thr); *lines=BITS(ABAND->nz_lines);
    *avoid=ABAND->avoid_holes; return true;
}
PSY_T(entropy, uint64_t band, uint64_t pe, uint64_t constant, uint64_t active)
{
    ABAND->pe=REAL(pe); ABAND->pe_const=REAL(constant); ABAND->active_lines=REAL(active); return true;
}
PSY_T(avoidance, uint64_t band, uint64_t value) { ABAND->avoid_holes=value; return true; }
PSY_T(frame_state, uint64_t job, uint64_t *frame, uint64_t *fill, uint64_t *low, uint64_t *high)
{
    *frame=(uint32_t)AJOB->pctx->frame_bits; *fill=(uint32_t)AJOB->pctx->fill_level;
    *low=BITS(AJOB->pctx->pe.min); *high=BITS(AJOB->pctx->pe.max); return true;
}
PSY_T(update, uint64_t job, uint64_t fill, uint64_t low, uint64_t high)
{
    AJOB->pctx->fill_level=(int32_t)fill; AJOB->pctx->pe.min=REAL(low); AJOB->pctx->pe.max=REAL(high); return true;
}
PSY_A(measure, uint64_t job, uint64_t cutoff)
{
    return vive_aac_psy_threshold(job, (const uint8_t *)AJOB->coefs, 1024 * sizeof(float),
                                  AJOB->sizes, AJOB->num_bands, cutoff, AJOB->wi->num_windows,
                                  AJOB->num_bands, HAVE_BIGENDIAN);
}
PSY_T(set_thr, uint64_t job, uint64_t i, uint64_t energy, uint64_t thr, uint64_t lines)
{
    AacPsyBand *b=&AJOB->pch->band[i];
    b->energy=REAL(energy); b->thr=REAL(thr); b->nz_lines=REAL(lines); return true;
}
#undef PSY_A
#undef PSY_T
#undef AJOB
#undef ABAND
#undef BITS
#undef REAL

static void psy_3gpp_analyze(FFPsyContext *ctx, int channel,
                             const float **coeffs, const FFPsyWindowInfo *wi)
{
    ViveAACPsyGroup group = { .ctx = ctx, .first = channel, .coefs = coeffs, .wi = wi };
    av_assert0(vive_aac_psy_analyze((uintptr_t)&group));
}
#endif
