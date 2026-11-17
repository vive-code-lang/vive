/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacConfig {
    GetBitContext *gb;
    AACDecContext *ac;
    AVCodecContext *ctx;
    OutputConfiguration *oc;
    AACUsacElemConfig *element;
    uint8_t map[MAX_ELEM_ID*4][3];
} ViveUsacConfig;
static inline AACUSACLoudnessInfo *usac_loud_at(ViveUsacConfig *s, unsigned album, unsigned index)
{
    return album ? &s->oc->usac.loudness.album_info[index] : &s->oc->usac.loudness.info[index];
}
static inline bool usac_cfg_result(int ret, uint64_t *reason)
{
    if (ret >= 0) return true;
    *reason = ret;
    return false;
}
/* ISO/IEC 23003-3, Table 74 — bsOutputChannelPos */
static const enum AVChannel usac_ch_pos_to_av[64] = {
    [0] = AV_CHAN_FRONT_LEFT,
    [1] = AV_CHAN_FRONT_RIGHT,
    [2] = AV_CHAN_FRONT_CENTER,
    [3] = AV_CHAN_LOW_FREQUENCY,
    [4] = AV_CHAN_SIDE_LEFT, // +110 degrees, Ls|LS|kAudioChannelLabel_LeftSurround
    [5] = AV_CHAN_SIDE_RIGHT, // -110 degrees, Rs|RS|kAudioChannelLabel_RightSurround
    [6] = AV_CHAN_FRONT_LEFT_OF_CENTER,
    [7] = AV_CHAN_FRONT_RIGHT_OF_CENTER,
    [8] = AV_CHAN_BACK_LEFT, // +135 degrees, Lsr|BL|kAudioChannelLabel_RearSurroundLeft
    [9] = AV_CHAN_BACK_RIGHT, // -135 degrees, Rsr|BR|kAudioChannelLabel_RearSurroundRight
    [10] = AV_CHAN_BACK_CENTER,
    [11] = AV_CHAN_SURROUND_DIRECT_LEFT,
    [12] = AV_CHAN_SURROUND_DIRECT_RIGHT,
    [13] = AV_CHAN_SIDE_SURROUND_LEFT, // +90 degrees, Lss|SL|kAudioChannelLabel_LeftSideSurround
    [14] = AV_CHAN_SIDE_SURROUND_RIGHT, // -90 degrees, Rss|SR|kAudioChannelLabel_RightSideSurround
    [15] = AV_CHAN_WIDE_LEFT, // +60 degrees, Lw|FLw|kAudioChannelLabel_LeftWide
    [16] = AV_CHAN_WIDE_RIGHT, // -60 degrees, Rw|FRw|kAudioChannelLabel_RightWide
    [17] = AV_CHAN_TOP_FRONT_LEFT,
    [18] = AV_CHAN_TOP_FRONT_RIGHT,
    [19] = AV_CHAN_TOP_FRONT_CENTER,
    [20] = AV_CHAN_TOP_BACK_LEFT,
    [21] = AV_CHAN_TOP_BACK_RIGHT,
    [22] = AV_CHAN_TOP_BACK_CENTER,
    [23] = AV_CHAN_TOP_SIDE_LEFT,
    [24] = AV_CHAN_TOP_SIDE_RIGHT,
    [25] = AV_CHAN_TOP_CENTER,
    [26] = AV_CHAN_LOW_FREQUENCY_2,
    [27] = AV_CHAN_BOTTOM_FRONT_LEFT,
    [28] = AV_CHAN_BOTTOM_FRONT_RIGHT,
    [29] = AV_CHAN_BOTTOM_FRONT_CENTER,
    [30] = AV_CHAN_TOP_SURROUND_LEFT, ///< +110 degrees, Lvs, TpLS
    [31] = AV_CHAN_TOP_SURROUND_RIGHT, ///< -110 degrees, Rvs, TpRS
};


static inline bool ff_vive_usac_read(uint64_t job, uint64_t width, uint64_t *value)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    *value = get_bits_long(s->gb, width);
    return true;
}

static inline bool ff_vive_usac_skip(uint64_t job, uint64_t width)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    skip_bits_long(s->gb, width);
    return true;
}

static inline bool ff_vive_usac_loud_count(uint64_t job, uint64_t albums, uint64_t infos)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->oc->usac.loudness.nb_album=albums; s->oc->usac.loudness.nb_info=infos;
    return true;
}

static inline bool ff_vive_usac_loud_info(uint64_t job, uint64_t album, uint64_t i, uint64_t drc, uint64_t mix, uint64_t sp, uint64_t sl, uint64_t tp, uint64_t tl, uint64_t measurement, uint64_t reliability, uint64_t count)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    AACUSACLoudnessInfo *l=usac_loud_at(s,album,i);
    l->drc_set_id = drc;
    l->downmix_id = mix;
    l->sample_peak.present = sp;
    l->true_peak.present = tp;
    l->nb_measurements = count;
    if (sp) l->sample_peak.lvl=sl;
    if (tp) { l->true_peak.lvl=tl; l->true_peak.measurement=measurement; l->true_peak.reliability=reliability; }
    return true;
}

static inline bool ff_vive_usac_loud_measure(uint64_t job, uint64_t album, uint64_t i, uint64_t j, uint64_t method, uint64_t value, uint64_t system, uint64_t reliability)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    AACUSACLoudnessInfo *l=usac_loud_at(s,album,i);
    l->measurements[j].method_def = method;
    l->measurements[j].method_val = value;
    l->measurements[j].measurement = system;
    l->measurements[j].reliability = reliability;
    return true;
}

static inline bool ff_vive_usac_sbr_header(uint64_t job, uint64_t harmonic, uint64_t tes, uint64_t pvc)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->sbr.harmonic_sbr = harmonic;
    s->element->sbr.bs_intertes = tes;
    s->element->sbr.bs_pvc = pvc;
    return true;
}

static inline bool ff_vive_usac_sbr_config(uint64_t job, uint64_t start, uint64_t stop, uint64_t scale, uint64_t alter, uint64_t noise, uint64_t bands, uint64_t gain, uint64_t interp, uint64_t smooth)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->sbr.dflt.start_freq = start;
    s->element->sbr.dflt.stop_freq = stop;
    s->element->sbr.dflt.freq_scale = scale;
    s->element->sbr.dflt.alter_scale = alter;
    s->element->sbr.dflt.noise_bands = noise;
    s->element->sbr.dflt.limiter_bands = bands;
    s->element->sbr.dflt.limiter_gains = gain;
    s->element->sbr.dflt.interpol_freq = interp;
    s->element->sbr.dflt.smoothing_mode = smooth;
    return true;
}

static inline bool ff_vive_usac_mps_header(uint64_t job, uint64_t idx, uint64_t freq, uint64_t gain, uint64_t shape, uint64_t decor, uint64_t high, uint64_t phase, uint64_t present)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->mps.freq_res = freq;
    s->element->mps.fixed_gain = gain;
    s->element->mps.temp_shape_config = shape;
    s->element->mps.decorr_config = decor;
    s->element->mps.high_rate_mode = high;
    s->element->mps.phase_coding = phase;
    s->element->mps.otts_bands_phase_present = present;
    return true;
}

static inline bool ff_vive_usac_mps_bands(uint64_t job, uint64_t bands)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->mps.otts_bands_phase=bands;
    return true;
}

static inline bool ff_vive_usac_mps_residual(uint64_t job, uint64_t flag, uint64_t bands, uint64_t pseudo, uint64_t env)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->mps.residual_coding = flag;
    s->element->mps.residual_bands = bands;
    s->element->mps.pseudo_lr = pseudo;
    s->element->mps.env_quant_mode = env;
    return true;
}

static inline bool ff_vive_usac_choose_stereo(uint64_t job, uint64_t idx)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->stereo_config_index=idx;
    return true;
}

static inline bool ff_vive_usac_cfg_problem(uint64_t job, uint64_t reason, uint64_t *code)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    if (reason==5 || reason==6) {
        avpriv_report_missing_feature(s->ac->avctx, reason==5 ? "loudnessInfoV1" : "AAC USAC eSBR");
        *code=AVERROR_PATCHWELCOME;
    } else *code=reason==7 ? AVERROR_INVALIDDATA : AVERROR(EINVAL);
    return true;
}

static inline bool ff_vive_usac_rate_index(uint64_t job, uint64_t idx, uint64_t *rate)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    *rate = (uint32_t)ff_aac_usac_samplerate[idx];
    return true;
}

static inline bool ff_vive_usac_set_rate(uint64_t job, uint64_t rate, uint64_t frame, uint64_t is_short, uint64_t size, uint64_t core, uint64_t ratio)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->oc->usac.core_sbr_frame_len_idx = frame;
    s->oc->usac.core_frame_len = size;
    s->oc->m4ac.frame_length_short=is_short;
    s->ctx->sample_rate=s->oc->m4ac.ext_sample_rate=rate;
    s->oc->m4ac.sample_rate=core;
    s->oc->m4ac.sampling_index=ff_aac_sample_rate_idx(core);
    s->oc->m4ac.sbr=ratio!=0;
    return true;
}

static inline bool ff_vive_usac_layout_begin(uint64_t job, uint64_t count, uint64_t *reason)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    av_channel_layout_uninit(&s->ac->oc[1].ch_layout);
    return usac_cfg_result(av_channel_layout_custom_init(&s->ac->oc[1].ch_layout,count),reason);
}

static inline bool ff_vive_usac_layout_slot(uint64_t job, uint64_t i, uint64_t pos)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->ac->oc[1].ch_layout.u.map[i].id=usac_ch_pos_to_av[pos];
    return true;
}

static inline bool ff_vive_usac_layout_done(uint64_t job, uint64_t *reason)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    int ret=av_channel_layout_retype(&s->ac->oc[1].ch_layout,AV_CHANNEL_ORDER_NATIVE,AV_CHANNEL_LAYOUT_RETYPE_FLAG_CANONICAL);
    if (ret>=0) ret=av_channel_layout_copy(&s->ctx->ch_layout,&s->ac->oc[1].ch_layout);
    return usac_cfg_result(ret,reason);
}

static inline bool ff_vive_usac_default_layout(uint64_t job, uint64_t id, uint64_t *count, uint64_t *reason)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    int elements, ret=ff_aac_set_default_channel_config(s->ac,s->ctx,s->map,&elements,id);
    if (ret) { *reason=ret; return false; }
    *count=0;
    for (int k=0;k<elements;k++) *count += s->map[k][0]==TYPE_CPE ? 2 : 1;
    return true;
}

static inline bool ff_vive_usac_element_count(uint64_t job, uint64_t n)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->oc->usac.nb_elems=n;
    return true;
}

static inline bool ff_vive_usac_element_begin(uint64_t job, uint64_t i, uint64_t kind)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element=&s->oc->usac.elems[i];
    memset(s->element,0,sizeof(*s->element));
    s->element->type=kind;
    av_log(s->ac->avctx,AV_LOG_DEBUG,"Element present: idx %i, type %i\n",(int)i,(int)kind);
    return true;
}

static inline bool ff_vive_usac_element_core(uint64_t job, uint64_t warp, uint64_t noise, uint64_t ratio)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->tw_mdct = warp;
    s->element->noise_fill = noise;
    s->element->sbr.ratio = ratio;
    return true;
}

static inline bool ff_vive_usac_element_ext(uint64_t job, uint64_t tag, uint64_t length, uint64_t frag, uint64_t cfg_length)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->element->ext.type=ID_EXT_ELE_FILL;
    s->element->ext.default_len=length;
    s->element->ext.payload_frag=frag;
    av_log(s->ac->avctx,AV_LOG_DEBUG,"Extension present: type %i, len %i\n",(int)tag,(int)cfg_length);
    return true;
}

static inline bool ff_vive_usac_map_slot(uint64_t job, uint64_t slot, uint64_t kind, uint64_t id, uint64_t custom)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    static const enum RawDataBlockType mapped[]={TYPE_SCE,TYPE_CPE,TYPE_LFE};
    s->map[slot][0]=mapped[kind];
    s->map[slot][1]=id;
    if (custom) s->map[slot][2]=kind==ID_USAC_LFE ? AAC_CHANNEL_LFE : AAC_CHANNEL_FRONT;
    return true;
}

static inline bool ff_vive_usac_map_out(uint64_t job, uint64_t count, uint64_t *reason)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    int ret=ff_aac_output_configure(s->ac,s->map,count,OC_GLOBAL_HDR,0);
    if (ret<0) { av_log(s->ctx,AV_LOG_ERROR,"Unable to parse channel config!\n"); s->oc->usac.nb_elems=0; }
    return usac_cfg_result(ret,reason);
}

static inline bool ff_vive_usac_set_id(uint64_t job, uint64_t id)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->oc->usac.stream_identifier=id;
    return true;
}

static inline bool ff_vive_usac_config_log(uint64_t job, uint64_t kind, uint64_t value)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    if (kind==1) av_log(s->ac->avctx,AV_LOG_ERROR,"Too many elements: %i\n",(int)value);
    else if (kind==2) av_log(s->ac->avctx,AV_LOG_ERROR,"Too many channels for the channel configuration\n");
    else av_log(s->ctx,AV_LOG_WARNING,"Invalid fill bytes: %i\n",(int)value);
    return true;
}

static inline bool ff_vive_usac_config_done(uint64_t job, uint64_t *reason)
{
    ViveUsacConfig *s = (ViveUsacConfig *)(uintptr_t)job;
    s->ac->avctx->profile=AV_PROFILE_AAC_USAC;
    return usac_cfg_result(ff_aac_usac_reset_state(s->ac,s->oc),reason);
}

#include "vive_usac_config_local.h"
static inline uint32_t get_escaped_value(GetBitContext *gb, int first, int second, int third)
{
    ViveUsacConfig j = { .gb = gb };
    uint64_t value;
    return vive_usac_escaped((uintptr_t)&j, first, second, third, &value) ? value : 0;
}
int ff_aac_usac_config_decode(AACDecContext *ac, AVCodecContext *ctx, GetBitContext *gb, OutputConfiguration *oc, int channel_config)
{
    if (!ac) return AVERROR_PATCHWELCOME;
    ViveUsacConfig j = { .gb = gb, .ac = ac, .ctx = ctx, .oc = oc };
    memset(&oc->usac, 0, sizeof(oc->usac));
    uint64_t status;
    return vive_usac_config((uintptr_t)&j, &status) ? (int)status : AVERROR_INVALIDDATA;
}
