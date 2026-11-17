/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>

typedef struct RTMPMedia { RTMPContext *rt; RTMPPacket *packet; } RTMPMedia;
static int update_offset(RTMPContext *rt,int size)
{
    uint64_t start,total,off,ok;
    if (!vive_rtmp_flv_offset(rt->flv_off,rt->flv_size,size,AVERROR(EINVAL),AVERROR(ERANGE),&start,&total,&off,&ok)) return AVERROR_BUG;
    if (ok) { rt->flv_size=total; rt->flv_off=off; }
    return (int)start;
}
bool ff_vive_rtmp_media_alloc(uint64_t ref,uint64_t size,uint64_t *result)
{
    RTMPContext *rt=((RTMPMedia *)(uintptr_t)ref)->rt;
    int old=update_offset(rt,size);
    if (old<0) { *result=old; return true; }
    int ret=av_reallocp(&rt->flv_data,rt->flv_size);
    if (ret<0) { rt->flv_size=rt->flv_off=0; *result=ret; }
    else *result=old;
    return true;
}
bool ff_vive_rtmp_media_present(uint64_t ref,uint64_t type)
{
    RTMPContext *rt=((RTMPMedia *)(uintptr_t)ref)->rt;
    if (type==RTMP_PT_VIDEO) rt->has_video=1;
    else rt->has_audio=1;
    return true;
}
bool ff_vive_rtmp_media_write(uint64_t ref,uint64_t start,uint64_t skip,uint64_t aggregate,uint64_t *status)
{
    RTMPMedia *m=(RTMPMedia *)(uintptr_t)ref;
    RTMPPacket *p=m->packet; RTMPContext *rt=m->rt;
    uint64_t end;
    bool ok=aggregate ? vive_rtmp_flv_aggregate(p->data,p->size,p->timestamp,rt->flv_data,rt->flv_size,start,&end)
                      : vive_rtmp_flv_tag(p->data+skip,p->size-skip,p->type,p->timestamp,rt->flv_data,rt->flv_size,start,&end);
    if (!ok) { *status=AVERROR_BUG; return true; }
    if (end!=rt->flv_size) { av_log(rt,AV_LOG_WARNING,"Incomplete flv packets in RTMP_PT_METADATA packet\n"); rt->flv_size=end; }
    *status=0; return true;
}
static int append_flv_data(RTMPContext *rt,RTMPPacket *pkt,int skip)
{
    RTMPMedia m={rt,pkt}; uint64_t result;
    return vive_rtmp_append_media((uintptr_t)&m,pkt->type,pkt->size,skip,0,AVERROR(ERANGE),&result) ? (int)result : AVERROR_BUG;
}
static int handle_metadata(RTMPContext *rt,RTMPPacket *pkt)
{
    RTMPMedia m={rt,pkt}; uint64_t result;
    return vive_rtmp_append_media((uintptr_t)&m,pkt->type,pkt->size,0,1,AVERROR(ERANGE),&result) ? (int)result : AVERROR_BUG;
}
bool ff_vive_rtmp_metadata_present(uint64_t ref) { ((RTMPMedia *)(uintptr_t)ref)->rt->received_metadata=1; return true; }
bool ff_vive_rtmp_amf_size(uint64_t ref,const uint8_t *data,size_t n,uint64_t *size)
{
    *size=ff_amf_tag_size(data,data+n); return true;
}
bool ff_vive_rtmp_notify_append(uint64_t ref,uint64_t skip,uint64_t *status)
{
    RTMPMedia *m=(RTMPMedia *)(uintptr_t)ref; *status=append_flv_data(m->rt,m->packet,skip); return true;
}
static int handle_notify(URLContext *s,RTMPPacket *packet)
{
    RTMPMedia m={s->priv_data,packet}; uint64_t result;
    return vive_rtmp_notify((uintptr_t)&m,packet->data,packet->size,AVERROR_INVALIDDATA,&result) ? (int)result : AVERROR_BUG;
}
