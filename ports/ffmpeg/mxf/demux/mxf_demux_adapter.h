/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_MXF_DEMUX_LOCAL
#include VIVE_MXF_DEMUX_LOCAL
#else
#include "mxf_demux.h"
#endif
bool ff_vive_mxf_r8(uint64_t io,uint64_t *v){*v=avio_r8((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_rb32(uint64_t io,uint64_t *v){*v=avio_rb32((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_feof(uint64_t io,uint64_t *v){*v=avio_feof((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_tell(uint64_t io,uint64_t *v){*v=avio_tell((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_klv_at(uint64_t j,uint64_t at){((KLVPacket*)(uintptr_t)j)->offset=at;return true;}
bool ff_vive_mxf_klv_length(uint64_t j,uint64_t n){((KLVPacket*)(uintptr_t)j)->length=n;return true;}
bool ff_vive_mxf_klv_next(uint64_t j,uint64_t at){((KLVPacket*)(uintptr_t)j)->next_klv=at;return true;}
bool ff_vive_mxf_key_tail(uint64_t job,uint64_t io,uint64_t *result)
{
    KLVPacket *k=(KLVPacket*)(uintptr_t)job;
    memcpy(k->key,mxf_klv_key,4);
    *result=ffio_read_size((AVIOContext*)(uintptr_t)io,k->key+4,12);return true;
}
bool ff_vive_mxf_track_info(uint64_t format,uint64_t i,uint64_t *present,uint64_t *sid,uint64_t *number)
{
    AVFormatContext *s=(AVFormatContext*)(uintptr_t)format;MXFTrack *t=s->streams[i]->priv_data;
    *present=!!t;*sid=t?t->body_sid:0;*number=t?AV_RB32(t->track_number):0;return true;
}
bool ff_vive_mxf_partition(uint64_t id,uint64_t i,uint64_t *at,uint64_t *sid)
{
    MXFPartition *p=((MXFContext*)(uintptr_t)id)->partitions+i;*at=p->pack_ofs;*sid=p->body_sid;return true;
}

static int64_t klv_decode_ber_length(AVIOContext *pb,int *llen)
{
    uint64_t n,width;av_assert0(vive_mxf_read_ber((uintptr_t)pb,AVERROR_INVALIDDATA,&n,&width));
    if(llen&&width)*llen=width;
    return (int64_t)n;
}
static int mxf_read_sync(AVIOContext *pb,const uint8_t *key,unsigned size)
{
    uint64_t found;av_assert0(vive_mxf_read_sync((uintptr_t)pb,key,size,&found));return found;
}
static int klv_read_packet(MXFContext *mxf,KLVPacket *klv,AVIOContext *pb)
{
    uint64_t ret;av_assert0(vive_mxf_klv_packet((uintptr_t)pb,(uintptr_t)klv,mxf->run_in,AVERROR_INVALIDDATA,&ret));
    return (int)ret;
}
static int mxf_get_stream_index(AVFormatContext *s,KLVPacket *klv,int sid)
{
    uint64_t index;av_assert0(vive_mxf_track((uintptr_t)s,s->nb_streams,sid,AV_RB32(klv->key+12),&index));return (int)index;
}
static int find_body_sid_by_absolute_offset(MXFContext *mxf,int64_t offset)
{
    uint64_t sid;av_assert0(vive_mxf_body_sid((uintptr_t)mxf,mxf->partitions_count,offset,&sid));return sid;
}
static int mxf_probe(const AVProbeData *p)
{
    uint64_t score;av_assert0(vive_mxf_probe_key(p->buf,p->buf_size,RUN_IN_MAX,AVPROBE_SCORE_MAX,&score));return score;
}
