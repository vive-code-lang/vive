/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include <vvenc_surface/frame_adapter.h>

typedef struct ViveVVInit {
    AVCodecContext *av;
    VVenCContext *s;
    vvenc_config cfg;
} ViveVVInit;

static av_always_inline ViveVVInit *vve(uint64_t ref)
{ return (ViveVVInit *)(uintptr_t)ref; }

bool ff_vive_vve_context(uint64_t ref, uint64_t *interlaced, uint64_t *closed, uint64_t *headers,
                        uint64_t *pass1, uint64_t *pass2, uint64_t *br, uint64_t *peak,
                        uint64_t *threads, uint64_t *gop, uint64_t *level, uint64_t *has_level)
{
    ViveVVInit *j=vve(ref);
    AVCodecContext *av=j->av;
    *interlaced = !!(av->flags & AV_CODEC_FLAG_INTERLACED_DCT);
    *closed = !!(av->flags & AV_CODEC_FLAG_CLOSED_GOP);
    *headers = !!(av->flags & AV_CODEC_FLAG_GLOBAL_HEADER);
    *pass1 = !!(av->flags & AV_CODEC_FLAG_PASS1);
    *pass2 = !!(av->flags & AV_CODEC_FLAG_PASS2);
    *br=av->bit_rate; *peak=av->rc_max_rate; *threads=(int64_t)av->thread_count;
    *gop=(int64_t)av->gop_size; *level=(int64_t)av->level; *has_level=j->s->level!=NULL;
    return true;
}

bool ff_vive_vve_timebase(uint64_t ref, uint64_t *fn, uint64_t *fd, uint64_t *tn, uint64_t *td)
{
    AVCodecContext *av=vve(ref)->av;
    *fn=(int64_t)av->framerate.num; *fd=(int64_t)av->framerate.den;
    *tn=(int64_t)av->time_base.num; *td=(int64_t)av->time_base.den;
    return true;
}
bool ff_vive_vve_log_level(uint64_t ref, uint64_t *value)
{
    *value=(int64_t)av_log_get_level();
    return true;
}
bool ff_vive_vve_defaults(uint64_t ref, uint64_t fps)
{
    ViveVVInit *j=vve(ref);
    vvenc_config_default(&j->cfg);
    vvenc_init_default(&j->cfg, j->av->width, j->av->height, fps, j->av->bit_rate,
                       j->s->qp, (vvencPresetMode)j->s->preset);
    return true;
}
bool ff_vive_vve_verbosity(uint64_t ref, uint64_t ordinal)
{
    static const int levels[]={VVENC_SILENT,VVENC_WARNING,VVENC_NOTICE,VVENC_DETAILS};
    vve(ref)->cfg.m_verbosity=levels[ordinal];
    return true;
}
bool ff_vive_vve_threads(uint64_t ref,uint64_t count)
{ vve(ref)->cfg.m_numThreads=count; return true; }
bool ff_vive_vve_idr(uint64_t ref)
{ vve(ref)->cfg.m_DecodingRefreshType=VVENC_DRT_IDR; return true; }
bool ff_vive_vve_intra_gop(uint64_t ref)
{
    vvenc_config *cfg=&vve(ref)->cfg;
    cfg->m_GOPSize=1; cfg->m_IntraPeriod=1;
    return true;
}
bool ff_vive_vve_refresh(uint64_t ref)
{ ViveVVInit *j=vve(ref); j->cfg.m_IntraPeriodSec=j->s->intra_refresh_sec; return true; }
bool ff_vive_vve_packet_options(uint64_t ref)
{
    ViveVVInit *j=vve(ref);
    j->cfg.m_AccessUnitDelimiter=true; j->cfg.m_usePerceptQPA=j->s->qpa;
    j->cfg.m_levelTier=(vvencTier)j->s->tier;
    return true;
}
bool ff_vive_vve_level(uint64_t ref,uint64_t level)
{ vve(ref)->cfg.m_level=(vvencLevel)level; return true; }
bool ff_vive_vve_level_string(uint64_t ref,uint64_t *bad)
{
    ViveVVInit *j=vve(ref);
    *bad=vvenc_set_param(&j->cfg,"level",j->s->level)==VVENC_PARAM_BAD_VALUE;
    return true;
}
bool ff_vive_vve_timing(uint64_t ref,uint64_t rate,uint64_t scale)
{
    vvenc_config *cfg=&vve(ref)->cfg;
    cfg->m_FrameRate=rate; cfg->m_FrameScale=scale; cfg->m_TicksPerSecond=-1;
    cfg->m_internChromaFormat=VVENC_CHROMA_420; cfg->m_inputBitDepth[0]=10;
    return true;
}
bool ff_vive_vve_color_input(uint64_t ref,uint64_t *prim,uint64_t *matrix,uint64_t *trc,uint64_t *off)
{
    ViveVVInit *j=vve(ref);
    *prim=j->av->color_primaries; *matrix=j->av->colorspace; *trc=j->av->color_trc;
    *off=j->cfg.m_HdrMode==VVENC_HDR_OFF;
    return true;
}
bool ff_vive_vve_pri(uint64_t ref,uint64_t value)
{ vve(ref)->cfg.m_colourPrimaries=value; return true; }
bool ff_vive_vve_matrix(uint64_t ref,uint64_t value)
{ vve(ref)->cfg.m_matrixCoefficients=value; return true; }
bool ff_vive_vve_transfer(uint64_t ref,uint64_t value)
{ vve(ref)->cfg.m_transferCharacteristics=value; return true; }
bool ff_vive_vve_hdr(uint64_t ref,uint64_t ordinal)
{
    static const int modes[]={VVENC_HDR_PQ,VVENC_HDR_PQ_BT2020,VVENC_HDR_HLG,VVENC_HDR_HLG_BT2020};
    vve(ref)->cfg.m_HdrMode=modes[ordinal];
    return true;
}
bool ff_vive_vve_vui(uint64_t ref)
{
    vvenc_config *cfg=&vve(ref)->cfg;
    cfg->m_vuiParametersPresent=1; cfg->m_colourDescriptionPresent=true;
    return true;
}
bool ff_vive_vve_next_option(uint64_t ref,uint64_t cursor,uint64_t *entry)
{
    *entry=(uintptr_t)av_dict_iterate(vve(ref)->s->vvenc_opts,(const AVDictionaryEntry *)(uintptr_t)cursor);
    return true;
}
bool ff_vive_vve_option(uint64_t ref,uint64_t key,uint64_t *bad_name,uint64_t *bad_value,uint64_t *stats,uint64_t *pass)
{
    ViveVVInit *j=vve(ref);
    const AVDictionaryEntry *e=(const AVDictionaryEntry *)(uintptr_t)key;
    av_log(j->av,AV_LOG_DEBUG,"vvenc_set_param: '%s:%s'\n",e->key,e->value);
    int status=vvenc_set_param(&j->cfg,e->key,e->value);
    *bad_name=status==VVENC_PARAM_BAD_NAME; *bad_value=status==VVENC_PARAM_BAD_VALUE;
    *stats=!av_strcasecmp(e->key,"rcstatsfile");
    *pass=!av_strcasecmp(e->key,"passes") || !av_strcasecmp(e->key,"pass");
    return true;
}
bool ff_vive_vve_passes(uint64_t ref,uint64_t count)
{ vve(ref)->cfg.m_RCNumPasses=count; return true; }
bool ff_vive_vve_pass(uint64_t ref,uint64_t index)
{ vve(ref)->cfg.m_RCPass=index; return true; }
bool ff_vive_vve_peak(uint64_t ref,uint64_t rate,uint64_t *capped_quality)
{
#if VVENC_VERSION_INT >= AV_VERSION_INT(1,8,0)
    vve(ref)->cfg.m_RCMaxBitrate=rate;
#endif
    *capped_quality=VVENC_VERSION_INT >= AV_VERSION_INT(1,11,0);
    return true;
}
bool ff_vive_vve_create(uint64_t ref,uint64_t *present)
{
    VVenCContext *s=vve(ref)->s;
    s->encoder=vvenc_encoder_create(); *present=s->encoder!=NULL;
    return true;
}
bool ff_vive_vve_open(uint64_t ref,uint64_t *code)
{
    ViveVVInit *j=vve(ref);
    vvenc_set_msg_callback(&j->cfg,j->s->encoder,vvenc_log_callback);
    *code=(int64_t)vvenc_encoder_open(j->s->encoder,&j->cfg);
    return true;
}
bool ff_vive_vve_adapt(uint64_t ref,uint64_t *passes,uint64_t *pass)
{
    ViveVVInit *j=vve(ref);
    vvenc_get_config(j->s->encoder,&j->cfg);
    av_log(j->av,AV_LOG_INFO,"libvvenc version: %s\n",vvenc_get_version());
    *passes=j->cfg.m_RCNumPasses; *pass=j->cfg.m_RCPass;
    return true;
}
bool ff_vive_vve_report(uint64_t ref)
{
    ViveVVInit *j=vve(ref);
    av_log(j->av,AV_LOG_INFO,"%s\n",vvenc_get_config_as_string(&j->cfg,j->cfg.m_verbosity));
    return true;
}
bool ff_vive_vve_init_pass(uint64_t ref,uint64_t index,uint64_t *code)
{
    VVenCContext *s=vve(ref)->s;
    *code=(int64_t)vvenc_init_pass(s->encoder,index,s->stats);
    return true;
}
bool ff_vive_vve_allocate_au(uint64_t ref,uint64_t *present)
{
    VVenCContext *s=vve(ref)->s;
    s->au=vvenc_accessUnit_alloc(); *present=s->au!=NULL;
    return true;
}
bool ff_vive_vve_allocate_payload(uint64_t ref,uint64_t *present)
{
    ViveVVInit *j=vve(ref);
    vvenc_accessUnit_alloc_payload(j->s->au,j->av->width*j->av->height);
    *present=j->s->au->payload!=NULL;
    return true;
}
bool ff_vive_vve_headers(uint64_t ref,uint64_t *code,uint64_t *n)
{
    VVenCContext *s=vve(ref)->s;
    *code=(int64_t)vvenc_get_headers(s->encoder,s->au);
    *n=(int64_t)s->au->payloadUsedSize;
    return true;
}
bool ff_vive_vve_extra(uint64_t ref,uint64_t n,uint64_t *present)
{
    AVCodecContext *av=vve(ref)->av;
    av->extradata_size=n;
    av->extradata=av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);
    *present=av->extradata!=NULL;
    return true;
}
bool ff_vive_vve_copy_extra(uint64_t ref,uint64_t n)
{
    ViveVVInit *j=vve(ref);
    return vive_vvenc_payload(j->s->au->payload,n,j->av->extradata,n);
}
bool ff_vive_vve_start(uint64_t ref)
{ vve(ref)->s->encode_done=false; return true; }

bool ff_vive_vve_log_error(uint64_t ref,uint64_t kind,uint64_t entry)
{
    ViveVVInit *j=vve(ref);
    const AVDictionaryEntry *e=(const AVDictionaryEntry *)(uintptr_t)entry;
    switch (kind) {
    case 0: av_log(j->av,AV_LOG_ERROR,"interlaced not supported\n"); break;
    case 1: av_log(j->av,AV_LOG_ERROR,"Invalid level_idc: %s.\n",j->s->level); break;
    case 2: av_log(j->av,AV_LOG_ERROR,"Unknown vvenc option: %s.\n",e->key); break;
    case 3: av_log(j->av,AV_LOG_ERROR,"Invalid vvenc value for %s: %s.\n",e->key,e->value); break;
    case 4: av_log(j->av,AV_LOG_ERROR,"vvenc-params 2pass option 'rcstatsfile' not available. Use option 'passlogfile'\n"); break;
    case 5: av_log(j->av,AV_LOG_ERROR,"vvenc-params 2pass option '%s' not available. Use option 'pass'\n",e->key); break;
    case 6: av_log(j->av,AV_LOG_ERROR,"A bitrate must be set to use two pass mode.\n"); break;
    case 7: av_log(j->av,AV_LOG_ERROR,"Capped Constant Quality Factor mode (capped CQF) needs at least vvenc "
                   "version >= 1.11.0 (current version %s)\n",vvenc_get_version()); break;
    case 8: av_log(j->av,AV_LOG_ERROR,"cannot create libvvenc encoder\n"); break;
    case 9: av_log(j->av,AV_LOG_ERROR,"cannot open libvvenc encoder: %s\n",vvenc_get_last_error(j->s->encoder)); break;
    case 10: av_log(j->av,AV_LOG_ERROR,"cannot init pass %d: %s\n",j->cfg.m_RCPass,vvenc_get_last_error(j->s->encoder)); break;
    case 11: av_log(j->av,AV_LOG_FATAL,"cannot allocate memory for AU payload\n"); break;
    case 12: av_log(j->av,AV_LOG_FATAL,"cannot allocate payload memory of size %d\n",j->av->width*j->av->height); break;
    case 13: av_log(j->av,AV_LOG_ERROR,"cannot get (SPS,PPS) headers: %s\n",vvenc_get_last_error(j->s->encoder)); break;
    }
    return true;
}

static av_cold int vvenc_init(AVCodecContext *av)
{
    ViveVVInit job;
    uint64_t status;
    job.av=av; job.s=av->priv_data;
    av_assert0(vive_vvenc_init((uintptr_t)&job,(uint32_t)AVERROR(EINVAL),(uint32_t)AVERROR_EXTERNAL,
        (uint32_t)AVERROR(ENOMEM),(uint32_t)AVERROR_INVALIDDATA,&status));
    return (int32_t)status;
}
