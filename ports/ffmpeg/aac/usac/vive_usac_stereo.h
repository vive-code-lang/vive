/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacStereo {
    AACDecContext *ac;
    AACUSACConfig *config;
    AACUsacElemConfig *ec;
    ChannelElement *che;
    GetBitContext *gb;
} ViveUsacStereo;
static int setup_sce(AACDecContext *, SingleChannelElement *, AACUSACConfig *);
static inline ViveUsacStereo *usac_st(uint64_t j) { return (ViveUsacStereo *)(uintptr_t)j; }
static inline bool ff_vive_usac_st_read(uint64_t j,uint64_t width,uint64_t *value)
{ *value=get_bits_long(usac_st(j)->gb,width); return true; }
static inline bool ff_vive_usac_st_begin(uint64_t j,uint64_t *left,uint64_t *right,uint64_t *warp,uint64_t *stereo)
{
    ViveUsacStereo *s=usac_st(j); AACUsacStereo *us=&s->che->us;
    us->common_window=0; us->common_tw=0;
    memset(us->alpha_q_re,0,sizeof(us->alpha_q_re)); memset(us->alpha_q_im,0,sizeof(us->alpha_q_im));
    *left=s->che->ch[0].ue.core_mode; *right=s->che->ch[1].ue.core_mode;
    *warp=s->ec->tw_mdct; *stereo=s->ec->stereo_config_index;
    return true;
}
static inline bool ff_vive_usac_st_common(uint64_t j,uint64_t common)
{ usac_st(j)->che->us.common_window=common; return true; }
static inline bool ff_vive_usac_st_clear_prediction(uint64_t j)
{
    AACUsacStereo *us=&usac_st(j)->che->us;
    memset(us->prev_alpha_q_re,0,sizeof(us->prev_alpha_q_re)); memset(us->prev_alpha_q_im,0,sizeof(us->prev_alpha_q_im));
    return true;
}
static inline bool ff_vive_usac_st_window(uint64_t j,uint64_t seq,uint64_t kb,uint64_t *left,uint64_t *right)
{
    ChannelElement *che=usac_st(j)->che;
    for (int ch=0;ch<2;ch++) {
        IndividualChannelStream *ics=&che->ch[ch].ics;
        ics->window_sequence[1]=ics->window_sequence[0]; ics->window_sequence[0]=seq;
        ics->use_kb_window[1]=ics->use_kb_window[0]; ics->use_kb_window[0]=kb;
    }
    *left=che->ch[0].ics.window_sequence[1]; *right=che->ch[1].ics.window_sequence[1]; return true;
}
static inline bool ff_vive_usac_st_bands(uint64_t j,uint64_t left,uint64_t right,uint64_t grouping,uint64_t is_short)
{
    ChannelElement *c=usac_st(j)->che;
    c->ch[0].ics.max_sfb=left; c->ch[1].ics.max_sfb=right;
    if (is_short) c->ch[0].ue.scale_factor_grouping=c->ch[1].ue.scale_factor_grouping=grouping;
    return true;
}
static inline bool ff_vive_usac_st_setup(uint64_t j,uint64_t ch,uint64_t *error)
{
    ViveUsacStereo *s=usac_st(j); int ret=setup_sce(s->ac,&s->che->ch[ch],s->config);
    if (ret<0 && !ch) s->che->ch[1].ics.max_sfb=0;
    return usac_cfg_result(ret,error);
}
static inline bool ff_vive_usac_st_modes(uint64_t j,uint64_t mode,uint64_t *bands,uint64_t *groups)
{
    ChannelElement *c=usac_st(j)->che;
    *bands=c->max_sfb_ste=FFMAX(c->ch[0].ics.max_sfb,c->ch[1].ics.max_sfb);
    *groups=c->ch[0].ics.num_window_groups; c->us.ms_mask_mode=mode;
    memset(c->ms_mask,0,sizeof(c->ms_mask)); return true;
}
static inline bool ff_vive_usac_st_transmitted(uint64_t j,uint64_t i,uint64_t bit)
{ usac_st(j)->che->ms_mask[i]=bit; return true; }
static inline bool ff_vive_usac_st_all(uint64_t j)
{ ChannelElement *c=usac_st(j)->che; memset(c->ms_mask,0xff,sizeof(c->ms_mask)); return true; }
static inline bool ff_vive_usac_st_complex(uint64_t j,uint64_t independent,uint64_t *reason)
{
    ViveUsacStereo *s=usac_st(j); IndividualChannelStream *ics=&s->che->ch[0].ics;
    return usac_cfg_result(decode_usac_stereo_cplx(s->ac,&s->che->us,s->che,s->gb,ics->num_window_groups,ics->prev_num_window_groups,independent),reason);
}
static inline bool ff_vive_usac_st_warp(uint64_t j,uint64_t val,uint64_t *reason)
{
    ViveUsacStereo *s=usac_st(j);s->che->us.common_tw=val;
    avpriv_report_missing_feature(s->ac->avctx,"AAC USAC timewarping"); *reason=AVERROR_PATCHWELCOME;return true;
}
static inline bool ff_vive_usac_st_tns(uint64_t j,uint64_t lr,uint64_t left,uint64_t right)
{
    ChannelElement *c=usac_st(j)->che;c->us.tns_on_lr=lr;
    c->ch[0].ue.tns_data_present=left;c->ch[1].ue.tns_data_present=right;return true;
}
static inline bool ff_vive_usac_st_common_tns(uint64_t j,uint64_t *reason)
{
    ViveUsacStereo *s=usac_st(j);SingleChannelElement *a=&s->che->ch[0], *b=&s->che->ch[1];
    int ret=ff_aac_decode_tns(s->ac,&a->tns,s->gb,&a->ics);
    if (ret<0) return usac_cfg_result(ret,reason);
    memcpy(&b->tns,&a->tns,sizeof(b->tns));a->tns.present=b->tns.present=1;return true;
}
#include "vive_usac_stereo_local.h"
static int setup_sce(AACDecContext *ac, SingleChannelElement *sce, AACUSACConfig *config)
{
    uint64_t table, windows, count, prev; IndividualChannelStream *ics=&sce->ics;
    const int ri=ac->oc[1].m4ac.sampling_index;
    if (!vive_usac_group_window(ics->group_len,sizeof(ics->group_len),ics->window_sequence[0],config->core_frame_len,
                                sce->ue.scale_factor_grouping,ics->num_window_groups,&table,&windows,&count,&prev))
        return AVERROR_INVALIDDATA;
    const uint16_t *offsets[]={ff_swb_offset_96[ri],ff_swb_offset_128[ri],ff_swb_offset_768[ri],ff_swb_offset_1024[ri]};
    uint8_t limits[]={ff_aac_num_swb_96[ri],ff_aac_num_swb_128[ri],ff_aac_num_swb_768[ri],ff_aac_num_swb_1024[ri]};
    ics->prev_num_window_groups=prev;ics->num_window_groups=count;ics->num_windows=windows;
    ics->swb_offset=offsets[table];ics->num_swb=limits[table];
    ics->tns_max_bands=table<2 ? ff_tns_max_bands_usac_128[ri] : ff_tns_max_bands_usac_1024[ri];
    if (ics->max_sfb>ics->num_swb) {
        av_log(ac->avctx,AV_LOG_ERROR,"Number of scalefactor bands in group (%d) exceeds limit (%d).\n",ics->max_sfb,ics->num_swb);
        ics->max_sfb=0;return AVERROR(EINVAL);
    }
    for (int i=0;i<FF_ARRAY_ELEMS(sce->band_type);i++) sce->band_type[i]=ESC_BT;
    return 0;
}
static int decode_usac_stereo_info(AACDecContext *ac, AACUSACConfig *config, AACUsacElemConfig *ec, ChannelElement *che, GetBitContext *gb, int independent)
{
    ViveUsacStereo s={ac,config,ec,che,gb};uint64_t ret;
    return vive_usac_stereo((uintptr_t)&s,independent,&ret)? (int)ret : AVERROR_INVALIDDATA;
}
