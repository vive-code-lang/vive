/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacCore {
    AACDecContext *ac;
    AACUSACConfig *config;
    AACUsacElemConfig *ec;
    ChannelElement *che;
    GetBitContext *gb;
} ViveUsacCore;

static inline bool ff_vive_usac_core_read(uint64_t job, uint64_t width, uint64_t *value)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    *value = get_bits_long(s->gb,width);
    return true;
}

static inline bool ff_vive_usac_core_begin(uint64_t job, uint64_t *stereo_idx, uint64_t *ratio)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    s->che->us.common_window = 0;
    *stereo_idx=s->ec->stereo_config_index;
    *ratio=s->ec->sbr.ratio;
    return true;
}

static inline bool ff_vive_usac_core_mode(uint64_t job, uint64_t ch, uint64_t mode)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    sce->tns.present=0;
    sce->ue.tns_data_present=0;
    sce->ue.core_mode=mode;
    return true;
}

static inline bool ff_vive_usac_core_stereo(uint64_t job, uint64_t independent, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    return usac_cfg_result(decode_usac_stereo_info(s->ac,s->config,s->ec,s->che,s->gb,independent),reason);
}

static inline bool ff_vive_usac_core_fields(uint64_t job, uint64_t ch, uint64_t *mode, uint64_t *different, uint64_t *tns, uint64_t *common, uint64_t *noise, uint64_t *warp)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    *mode=sce->ue.core_mode;
    *different=s->che->ch[0].ue.core_mode != s->che->ch[1].ue.core_mode;
    *tns=sce->ue.tns_data_present;
    *common=s->che->us.common_window;
    *noise=s->ec->noise_fill;
    *warp=s->ec->tw_mdct && !s->che->us.common_tw;
    return true;
}

static inline bool ff_vive_usac_core_tns_present(uint64_t job, uint64_t ch, uint64_t active)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    sce->ue.tns_data_present=active;
    return true;
}

static inline bool ff_vive_usac_core_noise(uint64_t job, uint64_t ch, uint64_t level, uint64_t offset, uint64_t enabled)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    sce->ue.noise.level=level;
    if (enabled) sce->ue.noise.offset=offset;
    return true;
}

static inline bool ff_vive_usac_core_window(uint64_t job, uint64_t ch, uint64_t seq, uint64_t kb, uint64_t bands, uint64_t groups, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    IndividualChannelStream *ics=&sce->ics;
    ics->window_sequence[1]=ics->window_sequence[0];
    ics->window_sequence[0]=seq;
    ics->use_kb_window[1]=ics->use_kb_window[0];
    ics->use_kb_window[0]=kb;
    ics->max_sfb=bands;
    if (seq==EIGHT_SHORT_SEQUENCE) sce->ue.scale_factor_grouping=groups;
    return usac_cfg_result(setup_sce(s->ac,sce,s->config),reason);
}

static inline bool ff_vive_usac_core_lpd(uint64_t job, uint64_t ch, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    return usac_cfg_result(ff_aac_ldp_parse_channel_stream(s->ac,s->config,&sce->ue,s->gb),reason);
}

static inline bool ff_vive_usac_core_scalefactor(uint64_t job, uint64_t ch, uint64_t gain, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    return usac_cfg_result(decode_usac_scale_factors(s->ac,sce,s->gb,gain),reason);
}

static inline bool ff_vive_usac_core_tns(uint64_t job, uint64_t ch, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    sce->tns.present=1;
    return usac_cfg_result(ff_aac_decode_tns(s->ac,&sce->tns,s->gb,&sce->ics),reason);
}

static inline bool ff_vive_usac_core_coefficients(uint64_t job, uint64_t ch, uint64_t *windows, uint64_t *is_short, uint64_t *length, uint64_t *count)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    memset(sce->coeffs,0,1024*sizeof(float));
    *windows=sce->ics.num_windows;
    *is_short=sce->ics.window_sequence[0]==EIGHT_SHORT_SEQUENCE;
    *length=s->config->core_frame_len;
    *count=sce->ics.swb_offset[sce->ics.max_sfb];
    return true;
}

static inline bool ff_vive_usac_core_spectrum(uint64_t job, uint64_t ch, uint64_t window, uint64_t reset, uint64_t count, uint64_t size, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    return usac_cfg_result(decode_spectrum_ac(s->ac,sce->coeffs+window*128,s->gb,&sce->ue.ac,reset,count,size),reason);
}

static inline bool ff_vive_usac_core_fac(uint64_t job, uint64_t ch, uint64_t length, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    SingleChannelElement *sce=&s->che->ch[ch];
    return usac_cfg_result(ff_aac_parse_fac_data(&sce->ue,s->gb,1,length),reason);
}

static inline bool ff_vive_usac_core_sbr(uint64_t job, uint64_t channels, uint64_t independent, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    return usac_cfg_result(ff_aac_sbr_decode_usac_data(s->ac,s->che,s->ec,s->gb,channels,independent),reason);
}

static inline bool ff_vive_usac_core_mps(uint64_t job, uint64_t independent, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    return usac_cfg_result(parse_mps212(s->ac,s->config,&s->che->us.mps,s->ec,s->gb,independent),reason);
}

static inline bool ff_vive_usac_core_imdct(uint64_t job, uint64_t channels, uint64_t *sbr)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    spectrum_decode(s->ac,s->config,s->che,channels);
    *sbr=s->ac->oc[1].m4ac.sbr>0;
    return true;
}

static inline bool ff_vive_usac_core_apply_sbr(uint64_t job, uint64_t channels)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    s->ac->proc.sbr_apply(s->ac,s->che,channels==2 ? TYPE_CPE : TYPE_SCE,s->che->ch[0].output,s->che->ch[1].output);
    return true;
}

static inline bool ff_vive_usac_core_timewarp(uint64_t job, uint64_t *reason)
{
    ViveUsacCore *s=(ViveUsacCore *)(uintptr_t)job;
    avpriv_report_missing_feature(s->ac->avctx,"AAC USAC timewarping");
    *reason=AVERROR_PATCHWELCOME;
    return true;
}

#include "vive_usac_core_local.h"
static int decode_usac_core_coder(AACDecContext *ac, AACUSACConfig *config, AACUsacElemConfig *ec, ChannelElement *che,
                                  GetBitContext *gb, int independent, int channels)
{
    ViveUsacCore job = { ac, config, ec, che, gb };
    uint64_t status;
    return vive_usac_core((uintptr_t)&job, independent, channels, &status) ? (int)status : AVERROR_INVALIDDATA;
}
