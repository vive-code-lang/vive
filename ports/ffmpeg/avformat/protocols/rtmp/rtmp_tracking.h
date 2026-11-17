/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPTracked {
    RTMPContext *rt;
    const char *name;
    double id;
    char **found;
    RTMPPacket *packet;
} RTMPTracked;
bool ff_vive_rtmp_tracked_grow(uint64_t ref,uint64_t capacity,uint64_t *status)
{
    RTMPContext *rt=((RTMPTracked *)(uintptr_t)ref)->rt;
    int ret=av_reallocp_array(&rt->tracked_methods,capacity,sizeof(*rt->tracked_methods));
    if(ret<0) rt->nb_tracked_methods=rt->tracked_methods_size=0;
    else rt->tracked_methods_size=capacity;
    *status=ret;return true;
}
bool ff_vive_rtmp_tracked_save(uint64_t ref)
{
    RTMPTracked *j=(RTMPTracked *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    TrackedMethod *m=rt->tracked_methods+rt->nb_tracked_methods;
    if(!(m->name=av_strdup(j->name)))return false;
    m->id=j->id;rt->nb_tracked_methods++;return true;
}
bool ff_vive_rtmp_tracked_id(uint64_t ref,uint64_t index,uint64_t *same)
{
    RTMPTracked *j=(RTMPTracked *)(uintptr_t)ref;*same=j->rt->tracked_methods[index].id==j->id;return true;
}
bool ff_vive_rtmp_tracked_take(uint64_t ref,uint64_t index)
{
    RTMPTracked *j=(RTMPTracked *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    *j->found=rt->tracked_methods[index].name;
    memmove(&rt->tracked_methods[index],&rt->tracked_methods[index+1],sizeof(*rt->tracked_methods)*(rt->nb_tracked_methods-index-1));
    rt->nb_tracked_methods--;return true;
}
static int find_tracked_method(URLContext *s,RTMPPacket *p,int offset,char **tracked)
{
    RTMPTracked j={.rt=s->priv_data,.found=tracked};GetByteContext bc;
    if(p->size<offset)return AVERROR_INVALIDDATA;
    bytestream2_init(&bc,p->data+offset,p->size-offset);
    int ret=ff_amf_read_number(&bc,&j.id);
    if(ret<0)return ret;
    return vive_rtmp_track_find((uintptr_t)&j,j.rt->nb_tracked_methods)?0:AVERROR_BUG;
}
static void free_tracked_methods(RTMPContext *rt)
{
    for(int i=0;i<rt->nb_tracked_methods;i++)av_freep(&rt->tracked_methods[i].name);
    av_freep(&rt->tracked_methods);rt->nb_tracked_methods=rt->tracked_methods_size=0;
}
bool ff_vive_rtmp_track_packet(uint64_t ref,uint64_t *status)
{
    RTMPTracked *j=(RTMPTracked *)(uintptr_t)ref;GetByteContext bc;
    char name[128];int n;
    bytestream2_init(&bc,j->packet->data,j->packet->size);
    int ret=ff_amf_read_string(&bc,(uint8_t *)name,sizeof(name),&n);
    if(ret>=0)ret=ff_amf_read_number(&bc,&j->id);
    if(ret<0){*status=ret;return true;}
    j->name=name;
    return vive_rtmp_track_add(ref,j->rt->nb_tracked_methods,j->rt->tracked_methods_size,AVERROR(ENOMEM),status);
}
bool ff_vive_rtmp_packet_wire(uint64_t ref,uint64_t *status)
{
    RTMPTracked *j=(RTMPTracked *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    *status=ff_rtmp_packet_write(rt->stream,j->packet,rt->out_chunk_size,&rt->prev_pkt[1],&rt->nb_prev_pkt[1]);return true;
}
bool ff_vive_rtmp_packet_dispose(uint64_t ref){ff_rtmp_packet_destroy(((RTMPTracked *)(uintptr_t)ref)->packet);return true;}
static int rtmp_send_packet(RTMPContext *rt,RTMPPacket *p,int track)
{
    RTMPTracked j={.rt=rt,.packet=p};uint64_t result;
    return vive_rtmp_send((uintptr_t)&j,p->type,track,&result)?(int)result:AVERROR_BUG;
}
