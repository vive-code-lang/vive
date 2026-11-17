/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_LIFECYCLE_ADAPTER_H
#define VIVE_AAC_LAYOUT_LIFECYCLE_ADAPTER_H
#include <vive_aac_layout.h>
#include <string.h>
#include "libavutil/intfloat.h"

typedef struct ViveAACInit {
    AVCodecContext *avctx;
    uint8_t map[MAX_ELEM_ID * 4][3];
    int tags;
} ViveAACInit;

#define AAC_LIFE(name, ...) \
    bool ff_vive_aaclife_##name(__VA_ARGS__); \
    bool ff_vive_aaclife_##name(__VA_ARGS__)
#define LIFE_AC ((AACDecContext *)(uintptr_t)context)
#define LIFE_JOB ((ViveAACInit *)(uintptr_t)job)

/* The context and function pointer for each transform occupy distinct FFmpeg fields. */
typedef struct ViveAACTransform {
    size_t context;
    size_t function;
} ViveAACTransform;
#define AAC_TX_SLOT(name) { offsetof(AACDecContext, name), offsetof(AACDecContext, name##_fn) }
static const ViveAACTransform vive_aac_transform_slots[] = {
    AAC_TX_SLOT(mdct96), AAC_TX_SLOT(mdct120), AAC_TX_SLOT(mdct128),
    AAC_TX_SLOT(mdct480), AAC_TX_SLOT(mdct512), AAC_TX_SLOT(mdct768),
    AAC_TX_SLOT(mdct960), AAC_TX_SLOT(mdct1024), AAC_TX_SLOT(mdct_ltp)
};
#undef AAC_TX_SLOT

AAC_LIFE(element, uint64_t context, uint64_t kind, uint64_t i, uint64_t *channel)
{
    *channel = (uintptr_t)LIFE_AC->che[kind][i];
    return true;
}
AAC_LIFE(clear_overlap, uint64_t channel, uint64_t side)
{
    SingleChannelElement *ch = &((ChannelElement *)(uintptr_t)channel)->ch[side];
    memset(ch->saved, 0, sizeof(ch->saved));
    return true;
}
AAC_LIFE(reset_usac, uint64_t context)
{
#if CONFIG_AAC_DECODER
    ff_aac_usac_reset_state(LIFE_AC, &LIFE_AC->oc[1]);
#endif
    return true;
}
AAC_LIFE(ext_count, uint64_t context, uint64_t config, uint64_t *n)
{
    *n = LIFE_AC->oc[config].usac.nb_elems;
    return true;
}
AAC_LIFE(unref_payload, uint64_t context, uint64_t config, uint64_t index)
{
    av_refstruct_unref(&LIFE_AC->oc[config].usac.elems[index].ext.pl_buf);
    return true;
}
AAC_LIFE(uninit_layout, uint64_t context, uint64_t config)
{
    av_channel_layout_uninit(&LIFE_AC->oc[config].ch_layout);
    return true;
}
AAC_LIFE(close_sbr, uint64_t context, uint64_t channel)
{
    LIFE_AC->proc.sbr_ctx_close((ChannelElement *)(uintptr_t)channel);
    return true;
}
AAC_LIFE(free_element, uint64_t context, uint64_t kind, uint64_t i)
{
    av_freep(&LIFE_AC->che[kind][i]);
    return true;
}
AAC_LIFE(uninit_transform, uint64_t context, uint64_t slot)
{
    uint8_t *ac = (uint8_t *)(uintptr_t)context;
    av_tx_uninit((AVTXContext **)(ac + vive_aac_transform_slots[slot].context));
    return true;
}
AAC_LIFE(free_dsp, uint64_t context)
{
    /* Floating- and fixed-point DSP handles occupy the same union. */
    av_freep(&LIFE_AC->fdsp);
    return true;
}
AAC_LIFE(inputs, uint64_t job, uint64_t *fixed, uint64_t *rate, uint64_t *extra, uint64_t *channels, uint64_t *explode)
{
    AVCodecContext *avctx = LIFE_JOB->avctx;
    *fixed = ((AACDecContext *)avctx->priv_data)->is_fixed;
    *rate = (uint32_t)avctx->sample_rate;
    *channels = (uint32_t)avctx->ch_layout.nb_channels;
    *extra = avctx->extradata_size > 0;
    *explode = !!(avctx->err_recognition & AV_EF_EXPLODE);
    return true;
}
AAC_LIFE(tables, uint64_t job)
{
    ff_aacdec_common_init_once();
    return true;
}
AAC_LIFE(bind, uint64_t job, uint64_t rate)
{
    AVCodecContext *avctx = LIFE_JOB->avctx;
    AACDecContext *ac = avctx->priv_data;
    ac->avctx = avctx;
    ac->oc[1].m4ac.sample_rate = (int32_t)rate;
    return true;
}
AAC_LIFE(parse_extra, uint64_t job, uint64_t *status)
{
    AVCodecContext *avctx = LIFE_JOB->avctx;
    AACDecContext *ac = avctx->priv_data;
    *status = (uint32_t)decode_audio_specific_config(ac, avctx, &ac->oc[1], avctx->extradata,
                                                     avctx->extradata_size * 8LL, 1);
    return true;
}
AAC_LIFE(set_implicit, uint64_t job, uint64_t sr, uint64_t channels, uint64_t cfg, uint64_t sbr, uint64_t ps)
{
    AACDecContext *ac = LIFE_JOB->avctx->priv_data;
    MPEG4AudioConfig *m = &ac->oc[1].m4ac;
    m->sampling_index = sr;
    m->channels = (int32_t)channels;
    m->chan_config = cfg;
    m->sbr = (int32_t)sbr;
    m->ps = (int32_t)ps;
    return true;
}
AAC_LIFE(default_layout, uint64_t job, uint64_t cfg, uint64_t *result)
{
    ViveAACInit *j = LIFE_JOB;
    *result = (uint32_t)ff_aac_set_default_channel_config(j->avctx->priv_data, j->avctx, j->map, &j->tags, cfg);
    return true;
}
AAC_LIFE(apply_layout, uint64_t job)
{
    ViveAACInit *j = LIFE_JOB;
    ff_aac_output_configure(j->avctx->priv_data, j->map, j->tags, OC_GLOBAL_HDR, 0);
    return true;
}
AAC_LIFE(channels, uint64_t job, uint64_t *channels)
{
    *channels = (uint32_t)LIFE_JOB->avctx->ch_layout.nb_channels;
    return true;
}
AAC_LIFE(excess, uint64_t job)
{
    av_log(LIFE_JOB->avctx, AV_LOG_ERROR, "Too many channels\n");
    return true;
}
AAC_LIFE(seed, uint64_t job, uint64_t seed)
{
    ((AACDecContext *)LIFE_JOB->avctx->priv_data)->random_state = seed;
    return true;
}
AAC_LIFE(init_transform, uint64_t job, uint64_t slot, uint64_t len, uint64_t inverse,
         uint64_t fixed, uint64_t scale_bits, uint64_t *status)
{
    uint8_t *ac = LIFE_JOB->avctx->priv_data;
    const ViveAACTransform *t = &vive_aac_transform_slots[slot];
    float scale = av_int2float((uint32_t)scale_bits);
    *status = (uint32_t)av_tx_init((AVTXContext **)(ac + t->context), (av_tx_fn *)(ac + t->function),
                                  fixed ? AV_TX_INT32_MDCT : AV_TX_FLOAT_MDCT, inverse, len, &scale, 0);
    return true;
}

#undef AAC_LIFE
#undef LIFE_AC
#undef LIFE_JOB

static av_cold void flush(AVCodecContext *avctx)
{
    vive_aac_layout_flush((uintptr_t)avctx->priv_data);
}
static av_cold int decode_close(AVCodecContext *avctx)
{
    vive_aac_layout_close((uintptr_t)avctx->priv_data);
    return 0;
}
av_cold int ff_aac_decode_init(AVCodecContext *avctx)
{
    ViveAACInit job = { .avctx = avctx };
    uint64_t status;
    if (!vive_aac_layout_init((uintptr_t)&job, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}
#endif
