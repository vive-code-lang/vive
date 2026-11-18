/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacFrame {
    AACDecContext *ac;
    AVCodecContext *ctx;
    OutputConfiguration *oc;
    GetBitContext *gb;
    int *got;
} ViveUsacFrame;

static int decode_usac_core_coder(AACDecContext *, AACUSACConfig *, AACUsacElemConfig *,
                                  ChannelElement *, GetBitContext *, int, int);
static int parse_ext_ele(AACDecContext *, AACUsacElemConfig *, GetBitContext *);
static const enum RawDataBlockType vive_usac_types[] = {TYPE_SCE, TYPE_CPE, TYPE_LFE};
static inline ViveUsacFrame *usac_job(uint64_t arg) { return (ViveUsacFrame *)(uintptr_t)arg; }

static inline bool ff_vive_usac_frame_begin(uint64_t arg, uint64_t *indep, uint64_t *elements)
{
    ViveUsacFrame *j = usac_job(arg);
    ff_aac_output_configure(j->ac, j->oc->layout_map, j->oc->layout_map_tags, j->oc->status, 0);
    j->ac->avctx->profile = AV_PROFILE_AAC_USAC;
    *indep = get_bits1(j->gb);
    *elements = j->oc->usac.nb_elems;
    return true;
}

static inline bool ff_vive_usac_frame_element(uint64_t arg, uint64_t i, uint64_t *kind)
{
    *kind = usac_job(arg)->oc->usac.elems[i].type;
    return true;
}

static inline bool ff_vive_usac_frame_core(uint64_t arg, uint64_t i, uint64_t kind, uint64_t id,
                                           uint64_t indep, uint64_t channels, uint64_t *reason)
{
    ViveUsacFrame *j = usac_job(arg);
    enum RawDataBlockType type = vive_usac_types[kind];
    ChannelElement *che = ff_aac_get_che(j->ac, type, id);
    if (!che) {
        av_log(j->ac->avctx, AV_LOG_ERROR, "channel element %d.%d is not allocated\n", (int)type, (int)id);
        *reason = AVERROR_INVALIDDATA;
        return false;
    }
    int ret = decode_usac_core_coder(j->ac, &j->oc->usac, &j->oc->usac.elems[i], che, j->gb, indep, channels);
    if (ret < 0) { *reason = ret; return false; }
    che->present = 1;
    return true;
}

static inline bool ff_vive_usac_frame_extension(uint64_t arg, uint64_t i, uint64_t *reason)
{
    ViveUsacFrame *j = usac_job(arg);
    int ret = parse_ext_ele(j->ac, &j->oc->usac.elems[i], j->gb);
    if (ret < 0) { *reason = ret; return false; }
    return true;
}

static inline bool ff_vive_usac_frame_output(uint64_t arg, uint64_t *short_frame, uint64_t *ratio,
                                              uint64_t *configured, uint64_t *data)
{
    ViveUsacFrame *j = usac_job(arg);
    *short_frame = j->oc->m4ac.frame_length_short;
    *ratio = j->oc->usac.core_sbr_frame_len_idx;
    *configured = j->oc->status;
    *data = j->ac->frame->data[0] != NULL;
    return true;
}

static inline bool ff_vive_usac_frame_lock(uint64_t arg, uint64_t samples)
{
    ViveUsacFrame *j = usac_job(arg);
    j->ctx->sample_rate = j->oc->m4ac.ext_sample_rate;
    j->ctx->frame_size = samples;
    j->oc->status = OC_LOCKED;
    return true;
}

static inline bool ff_vive_usac_frame_missing(uint64_t arg, uint64_t *reason)
{
    av_log(usac_job(arg)->ctx, AV_LOG_ERROR, "no frame data found\n");
    *reason = AVERROR_INVALIDDATA;
    return true;
}

static inline bool ff_vive_usac_frame_publish(uint64_t arg, uint64_t samples, uint64_t indep)
{
    ViveUsacFrame *j = usac_job(arg);
    AVFrame *frame = j->ac->frame;
    if (samples) {
        frame->nb_samples = samples;
        frame->sample_rate = j->ctx->sample_rate;
    } else av_frame_unref(frame);
    frame->flags = indep ? AV_FRAME_FLAG_KEY : 0;
    *j->got = samples != 0;
    return true;
}

static inline bool ff_vive_usac_frame_mono(uint64_t arg, uint64_t *mode, uint64_t *stereo)
{
    ViveUsacFrame *j = usac_job(arg);
    *mode = j->ac->dmono_mode;
    *stereo = !av_channel_layout_compare(&j->oc->ch_layout, &(AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO);
    return true;
}

static inline bool ff_vive_usac_frame_alias(uint64_t arg, uint64_t lane)
{
    AVFrame *frame = usac_job(arg)->ac->frame;
    frame->data[lane] = frame->data[1 - lane];
    return true;
}

static inline bool ff_vive_usac_reset_elements(uint64_t arg, uint64_t *count)
{
    *count = usac_job(arg)->oc->usac.nb_elems;
    return true;
}

static inline bool ff_vive_usac_reset_kind(uint64_t arg, uint64_t i, uint64_t *kind)
{
    return ff_vive_usac_frame_element(arg, i, kind);
}

static inline bool ff_vive_usac_reset_channels(uint64_t arg, uint64_t i, uint64_t kind,
                                              uint64_t id, uint64_t channels)
{
    ViveUsacFrame *j = usac_job(arg);
    AACUsacElemConfig *e = &j->oc->usac.elems[i];
    ChannelElement *che = ff_aac_get_che(j->ac, vive_usac_types[kind], id);
    if (che) {
        memset(&che->us, 0, sizeof(che->us));
        if (e->sbr.ratio) ff_aac_sbr_config_usac(j->ac, che, e);
        for (unsigned ch = 0; ch < channels; ch++) memset(&che->ch[ch].ue, 0, sizeof(che->ch[ch].ue));
        che->ch[1].ue.noise.seed = 0x10932;
    }
    return true;
}

#include "vive_usac_frame_local.h"

int ff_aac_usac_reset_state(AACDecContext *ac, OutputConfiguration *oc)
{
    ViveUsacFrame job = { .ac = ac, .oc = oc };
    return vive_usac_reset((uintptr_t)&job) ? 0 : AVERROR_INVALIDDATA;
}

int ff_aac_usac_decode_frame(AVCodecContext *ctx, AACDecContext *ac, GetBitContext *gb, int *got)
{
    ViveUsacFrame job = { ac, ctx, &ac->oc[1], gb, got };
    uint64_t status;
    return vive_usac_frame((uintptr_t)&job, &status) ? (int)status : AVERROR_INVALIDDATA;
}
