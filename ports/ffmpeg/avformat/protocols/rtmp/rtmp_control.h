/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPIncoming { URLContext *s; RTMPContext *rt; RTMPPacket packet; } RTMPIncoming;
typedef struct RTMPControl { URLContext *s; RTMPContext *rt; RTMPPacket *packet; } RTMPControl;
static int handle_invoke(URLContext *,RTMPPacket *);
static int handle_notify(URLContext *,RTMPPacket *);
static int append_flv_data(RTMPContext *,RTMPPacket *,int);
static int handle_metadata(RTMPContext *,RTMPPacket *);

bool ff_vive_rtmp_control_note(uint64_t ref,uint64_t event,uint64_t type,uint64_t number)
{
    RTMPControl *c=(RTMPControl *)(uintptr_t)ref;
    static const char *short_packet[]={NULL,"Too short chunk size change packet (%d)\n",NULL,NULL,"Too short user control packet (%d)\n","Too short window acknowledgement size packet (%d)\n","Peer bandwidth packet is less than 4 bytes long (%d)\n"};
    static const char *bad_value[]={NULL,"Incorrect chunk size %d\n",NULL,NULL,NULL,"Incorrect window acknowledgement size %d\n","Incorrect set peer bandwidth %d\n"};
    static const char *set_value[]={NULL,"New incoming chunk size = %d\n",NULL,NULL,NULL,"Window acknowledgement size = %d\n","Max sent, unacked = %d\n"};
    switch (event) {
    case 0: av_log(c->s,AV_LOG_ERROR,short_packet[type],(int)number); break;
    case 1: av_log(c->s,AV_LOG_ERROR,bad_value[type],(int)number); break;
    case 2: av_log(c->s,AV_LOG_DEBUG,set_value[type],(int)number); break;
    case 3: av_log(c->s,AV_LOG_WARNING,"Ignoring SWFVerification request.\n"); break;
    case 4: av_log(c->s,AV_LOG_TRACE,"received bytes read report\n"); break;
    case 5: av_log(c->s,AV_LOG_VERBOSE,"Unknown packet type received 0x%02X\n",(unsigned)type); break;
    }
    return true;
}
bool ff_vive_rtmp_control_set(uint64_t ref,uint64_t field,uint64_t value)
{
    RTMPContext *rt=((RTMPControl *)(uintptr_t)ref)->rt;
    switch(field) { case 0:rt->out_chunk_size=value;break;case 1:rt->in_chunk_size=value;break;case 5:rt->receive_report_size=value;break;case 6:rt->max_sent_unacked=value;break; }
    return true;
}
bool ff_vive_rtmp_control_op(uint64_t ref,uint64_t op,uint64_t *result)
{
    RTMPControl *c=(RTMPControl *)(uintptr_t)ref;
    if (op==0) *result=ff_rtmp_packet_write(c->rt->stream,c->packet,c->rt->out_chunk_size,&c->rt->prev_pkt[1],&c->rt->nb_prev_pkt[1]);
    else if (op==1) *result=gen_pong(c->s,c->rt,c->packet);
    else *result=gen_swf_verification(c->s,c->rt);
    return true;
}
static int rtmp_control_packet(URLContext *s,RTMPPacket *p,int type)
{
    RTMPContext *rt=s->priv_data; RTMPControl c={s,rt,p}; uint64_t result;
    return vive_rtmp_control((uintptr_t)&c,p->data,p->size,type,rt->is_input,rt->swfsize,AVERROR_INVALIDDATA,&result) ? (int)result:AVERROR_BUG;
}
static int handle_chunk_size(URLContext *s,RTMPPacket *p) { return rtmp_control_packet(s,p,RTMP_PT_CHUNK_SIZE); }
static int handle_set_peer_bw(URLContext *s,RTMPPacket *p) { return rtmp_control_packet(s,p,RTMP_PT_SET_PEER_BW); }
static int handle_window_ack_size(URLContext *s,RTMPPacket *p) { return rtmp_control_packet(s,p,RTMP_PT_WINDOW_ACK_SIZE); }
bool ff_vive_rtmp_control_parse(uint64_t ref,uint64_t type,uint64_t *status)
{
    RTMPControl *c=(RTMPControl *)(uintptr_t)ref; *status=rtmp_control_packet(c->s,c->packet,type);return true;
}
bool ff_vive_rtmp_invoke_packet(uint64_t ref,uint64_t *status)
{
    RTMPControl *c=(RTMPControl *)(uintptr_t)ref; *status=handle_invoke(c->s,c->packet);return true;
}
static int rtmp_parse_result(URLContext *s,RTMPContext *rt,RTMPPacket *packet)
{
    RTMPControl c={s,rt,packet};uint64_t result;
#ifdef DEBUG
    ff_rtmp_packet_dump(s,packet);
#endif
    return vive_rtmp_dispatch((uintptr_t)&c,packet->type,&result) ? (int)result:AVERROR_BUG;
}
bool ff_vive_rtmp_packet_next(uint64_t ref,uint64_t *bytes,uint64_t *type,uint64_t *size,uint64_t *time)
{
    RTMPIncoming *c=(RTMPIncoming *)(uintptr_t)ref;RTMPContext *rt=c->rt;
    c->packet=(RTMPPacket){0};
    *bytes=ff_rtmp_packet_read(rt->stream,&c->packet,rt->in_chunk_size,&rt->prev_pkt[0],&rt->nb_prev_pkt[0]);
    *type=c->packet.type;*size=c->packet.size;*time=c->packet.timestamp;return true;
}
bool ff_vive_rtmp_packet_mark(uint64_t ref,uint64_t n,uint64_t time,uint64_t *bytes,uint64_t *previous,uint64_t *interval)
{
    RTMPContext *rt=((RTMPIncoming *)(uintptr_t)ref)->rt;
    rt->last_timestamp=time;rt->bytes_read+=n;*bytes=rt->bytes_read;*previous=rt->last_bytes_read;*interval=rt->receive_report_size;return true;
}
bool ff_vive_rtmp_packet_ack(uint64_t ref,uint64_t stamp,uint64_t *result)
{
    RTMPIncoming *c=(RTMPIncoming *)(uintptr_t)ref;
    av_log(c->s,AV_LOG_DEBUG,"Sending bytes read report\n");
    *result=gen_bytes_read(c->s,c->rt,stamp);return true;
}
bool ff_vive_rtmp_packet_acked(uint64_t ref)
{
    RTMPContext *rt=((RTMPIncoming *)(uintptr_t)ref)->rt;rt->last_bytes_read=rt->bytes_read;return true;
}
bool ff_vive_rtmp_parse_packet(uint64_t ref,uint64_t *result,uint64_t *state,uint64_t *reconnect)
{
    RTMPIncoming *c=(RTMPIncoming *)(uintptr_t)ref;
    *result=rtmp_parse_result(c->s,c->rt,&c->packet);*state=c->rt->state;*reconnect=c->rt->do_reconnect;return true;
}
bool ff_vive_rtmp_packet_drop(uint64_t ref) { ff_rtmp_packet_destroy(&((RTMPIncoming *)(uintptr_t)ref)->packet);return true; }
bool ff_vive_rtmp_packet_media(uint64_t ref,uint64_t type,uint64_t *result)
{
    RTMPIncoming *c=(RTMPIncoming *)(uintptr_t)ref;
    if (type==RTMP_PT_NOTIFY) *result=handle_notify(c->s,&c->packet);
    else if (type==RTMP_PT_METADATA) *result=handle_metadata(c->rt,&c->packet);
    else *result=append_flv_data(c->rt,&c->packet,0);
    return true;
}
static int get_packet(URLContext *s,int header)
{
    RTMPContext *rt=s->priv_data;RTMPIncoming c={.s=s,.rt=rt};uint64_t result;
    return vive_rtmp_get_packet((uintptr_t)&c,header,rt->state,rt->is_input,AVERROR_EOF,AVERROR(EAGAIN),AVERROR(EIO),&result) ? (int)result:AVERROR_BUG;
}
bool ff_vive_rtmp_flv_unread(uint64_t ref,uint64_t *left)
{
    RTMPContext *rt=((URLContext *)(uintptr_t)ref)->priv_data;*left=rt->flv_size-rt->flv_off;return true;
}
bool ff_vive_rtmp_flv_take(uint64_t ref,uint8_t *dst,size_t n)
{
    RTMPContext *rt=((URLContext *)(uintptr_t)ref)->priv_data;memcpy(dst,rt->flv_data+rt->flv_off,n);rt->flv_off+=n;return true;
}
bool ff_vive_rtmp_fill_packet(uint64_t ref,uint64_t *result){*result=get_packet((URLContext *)(uintptr_t)ref,0);return true;}
static int rtmp_read(URLContext *s,uint8_t *dst,int n)
{
    uint64_t result;return vive_rtmp_read_media((uintptr_t)s,dst,n,&result) ? (int)result:AVERROR_BUG;
}
