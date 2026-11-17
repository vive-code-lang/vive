/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveUsacMps { AACDecContext *ac; AACUsacMPSData *mps; GetBitContext *gb; } ViveUsacMps;

static inline bool ff_vive_usac_mps_read(uint64_t job, uint64_t width, uint64_t *value)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    *value=width?get_bits_long(s->gb,width):0;
    return true;
}

static inline bool ff_vive_usac_mps_framing(uint64_t job, uint64_t framing, uint64_t count)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->framing_type=framing;m->nb_param_sets=count;
    return true;
}

static inline bool ff_vive_usac_mps_set(uint64_t job, uint64_t i, uint64_t value)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->param_sets[i]=value;
    return true;
}

static inline bool ff_vive_usac_mps_last(uint64_t job, uint64_t idx, uint64_t *slot)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    *slot=m->param_sets[idx];
    return true;
}

static inline bool ff_vive_usac_mps_entropy(uint64_t job, uint64_t kind, uint64_t bands, uint64_t independent, uint64_t *code)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    int ret=ff_aac_ec_data_dec(s->gb,&m->ott[kind],kind,0,0,bands,independent,independent,m->nb_param_sets);
    *code=ret<0?(uint64_t)ret:0;
    return true;
}

static inline bool ff_vive_usac_mps_map(uint64_t job, uint64_t kind, uint64_t bands, uint64_t extend)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    ff_aac_map_index_data(&m->ott[kind],kind,m->ott_idx[kind],0,0,bands,m->nb_param_sets,m->param_sets,extend);
    return true;
}

static inline bool ff_vive_usac_mps_report(uint64_t job, uint64_t kind, uint64_t code)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    static const char *const text[]={"Error parsing OTT CLD data!\n","Error parsing OTT ICC data!\n","Error parsing OTT IPD data!\n","Error parsing TSD reshape data!\n"};
    av_log(s->ac->avctx,AV_LOG_ERROR,"%s",text[kind]);
    return true;
}

static inline bool ff_vive_usac_mps_opd(uint64_t job, uint64_t smooth)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->opd_smoothing_mode=smooth;
    return true;
}

static inline bool ff_vive_usac_mps_clear(uint64_t job)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    memset(m->smooth_mode,0,sizeof(m->smooth_mode));
    m->tsd_enable=0;
    return true;
}

static inline bool ff_vive_usac_mps_mode(uint64_t job, uint64_t i, uint64_t mode)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->smooth_mode[i]=mode;
    return true;
}

static inline bool ff_vive_usac_mps_time(uint64_t job, uint64_t i, uint64_t time)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->smooth_time[i]=time;
    return true;
}

static inline bool ff_vive_usac_mps_stride(uint64_t job, uint64_t i, uint64_t stride)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->freq_res_stride_smg[i]=stride;
    return true;
}

static inline bool ff_vive_usac_mps_smooth(uint64_t job, uint64_t i, uint64_t j, uint64_t value)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->smg_data[i][j]=value;
    return true;
}

static inline bool ff_vive_usac_mps_tsd_enabled(uint64_t job, uint64_t enabled)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->tsd_enable=enabled;
    return true;
}

static inline bool ff_vive_usac_mps_shaping(uint64_t job, uint64_t enabled)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->temp_shape_enable=enabled;
    return true;
}

static inline bool ff_vive_usac_mps_shape_ch(uint64_t job, uint64_t i, uint64_t enabled)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->temp_shape_enable_ch[i]=enabled;
    return true;
}

static inline bool ff_vive_usac_mps_reshape(uint64_t job, uint64_t *code)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    int ret=ff_aac_huff_dec_reshape(s->gb,m->temp_shape_data,16);
    *code=ret<0?(uint64_t)ret:0;
    return true;
}

static inline bool ff_vive_usac_mps_slots(uint64_t job, uint64_t count)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->tsd_num_tr_slots=count;
    return true;
}

static inline bool ff_vive_usac_mps_phase(uint64_t job, uint64_t i, uint64_t phase)
{
    ViveUsacMps *s=(ViveUsacMps *)(uintptr_t)job;
    AACUsacMPSData *m=s->mps;
    m->tsd_phase_data[i]=phase;
    return true;
}

#include "vive_usac_mps_frame_local.h"
static int parse_mps212(AACDecContext *ac, AACUSACConfig *config, AACUsacMPSData *mps, AACUsacElemConfig *ec,
                        GetBitContext *gb, int independent)
{
    ViveUsacMps job={ac,mps,gb}; uint64_t ret;
    return vive_usac_mps_frame((uintptr_t)&job,ec->mps.high_rate_mode,ec->mps.freq_res,config->core_sbr_frame_len_idx,
                               ec->mps.phase_coding,ec->mps.otts_bands_phase,ec->mps.temp_shape_config,independent,&ret)
           ? (int)ret : AVERROR_INVALIDDATA;
}
