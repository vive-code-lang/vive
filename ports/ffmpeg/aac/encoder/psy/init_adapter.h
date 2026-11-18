/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PSY_INIT_ADAPTER_H
#define VIVE_AAC_PSY_INIT_ADAPTER_H
#include "vive_aac_psy.h"
#include "libavutil/intfloat.h"

#define PSY_INIT_HOST(name, ...) \
    bool ff_vive_apsyi_##name(__VA_ARGS__); bool ff_vive_apsyi_##name(__VA_ARGS__)
#define PSY_INIT_CTX ((FFPsyContext *)(uintptr_t)job)
#define PSY_INIT_MODEL ((AacPsyContext *)PSY_INIT_CTX->model_priv_data)

PSY_INIT_HOST(settings, uint64_t job, uint64_t *bitrate, uint64_t *channels, uint64_t *rate,
              uint64_t *cutoff, uint64_t *qscale, uint64_t *quality)
{
    AVCodecContext *av = PSY_INIT_CTX->avctx;
    *bitrate = av->bit_rate;
    *channels = (uint32_t)av->ch_layout.nb_channels;
    *rate = (uint32_t)av->sample_rate;
    *cutoff = (uint32_t)PSY_INIT_CTX->cutoff;
    *qscale = !!(av->flags & AV_CODEC_FLAG_QSCALE);
    *quality = (uint32_t)av->global_quality;
    return true;
}
PSY_INIT_HOST(new_model, uint64_t job, uint64_t *ok)
{
    PSY_INIT_CTX->model_priv_data = av_mallocz(sizeof(AacPsyContext));
    *ok = !!PSY_INIT_CTX->model_priv_data;
    return true;
}
PSY_INIT_HOST(new_channels, uint64_t job, uint64_t count, uint64_t *ok)
{
    AacPsyContext *p = PSY_INIT_MODEL;
    p->ch = av_calloc(count, sizeof(*p->ch));
    *ok = !!p->ch;
    return true;
}
PSY_INIT_HOST(release_model, uint64_t job)
{
    av_freep(&PSY_INIT_CTX->model_priv_data);
    return true;
}
PSY_INIT_HOST(release_channels, uint64_t job)
{
    av_freep(&PSY_INIT_MODEL->ch);
    return true;
}
PSY_INIT_HOST(has_model, uint64_t job, uint64_t *present)
{
    *present = !!PSY_INIT_CTX->model_priv_data;
    return true;
}
PSY_INIT_HOST(reservoir, uint64_t job, uint64_t quality, uint64_t bitrate, uint64_t bits,
              uint64_t low, uint64_t high, uint64_t size)
{
    AacPsyContext *p = PSY_INIT_MODEL;
    p->global_quality = av_int2float(quality);
    p->chan_bitrate = (int32_t)bitrate;
    p->frame_bits = (int32_t)bits;
    p->pe.min = av_int2float(low);
    p->pe.max = av_int2float(high);
    PSY_INIT_CTX->bitres.size = p->fill_level = (int32_t)size;
    return true;
}
PSY_INIT_HOST(band_count, uint64_t job, uint64_t short_window, uint64_t *count)
{
    *count = PSY_INIT_CTX->num_bands[short_window];
    return true;
}
PSY_INIT_HOST(band_width, uint64_t job, uint64_t short_window, uint64_t band, uint64_t *width)
{
    *width = PSY_INIT_CTX->bands[short_window][band];
    return true;
}
PSY_INIT_HOST(set_bark, uint64_t job, uint64_t short_window, uint64_t band, uint64_t bits)
{
    PSY_INIT_MODEL->psy_coef[short_window][band].barks = av_int2float(bits);
    return true;
}
PSY_INIT_HOST(get_bark, uint64_t job, uint64_t short_window, uint64_t band, uint64_t *bits)
{
    *bits = av_float2int(PSY_INIT_MODEL->psy_coef[short_window][band].barks);
    return true;
}
PSY_INIT_HOST(set_ath, uint64_t job, uint64_t short_window, uint64_t band, uint64_t bits)
{
    PSY_INIT_MODEL->psy_coef[short_window][band].ath = av_int2float(bits);
    return true;
}
PSY_INIT_HOST(set_spread, uint64_t job, uint64_t short_window, uint64_t band, uint64_t low,
              uint64_t high, uint64_t energy_low, uint64_t energy_high, uint64_t snr)
{
    AacPsyCoeffs *c = &PSY_INIT_MODEL->psy_coef[short_window][band];
    c->spread_low[0] = av_int2float(low);
    c->spread_hi[0] = av_int2float(high);
    c->spread_low[1] = av_int2float(energy_low);
    c->spread_hi[1] = av_int2float(energy_high);
    c->min_snr = av_int2float(snr);
    return true;
}
PSY_INIT_HOST(set_attack, uint64_t job, uint64_t channel, uint64_t value)
{
    PSY_INIT_MODEL->ch[channel].attack_threshold = av_int2float(value);
    return true;
}
PSY_INIT_HOST(set_history, uint64_t job, uint64_t channel, uint64_t subblock, uint64_t value)
{
    PSY_INIT_MODEL->ch[channel].prev_energy_subshort[subblock] = av_int2float(value);
    return true;
}

#undef PSY_INIT_HOST
#undef PSY_INIT_CTX
#undef PSY_INIT_MODEL

static av_cold int psy_3gpp_init(FFPsyContext *ctx)
{
    uint64_t status;
    if (!vive_aac_psy_init((uintptr_t)ctx, &status))
        return AVERROR(EINVAL);
    return (int32_t)status;
}
static av_cold void psy_3gpp_end(FFPsyContext *ctx)
{
    vive_aac_psy_end((uintptr_t)ctx);
}
#endif
