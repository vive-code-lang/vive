/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>

typedef struct RTMPWrite { URLContext *s; RTMPContext *rt; RTMPPacket reply; } RTMPWrite;
bool ff_vive_rtmp_write_state(uint64_t ref,uint64_t *skip,uint64_t *used,uint64_t *size,uint64_t *off,uint64_t *type,uint64_t *count)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    *skip=rt->skip_bytes;*used=rt->flv_header_bytes;*size=rt->flv_size;*off=rt->flv_off;*type=rt->out_pkt.type;*count=rt->flv_nb_packets;return true;
}
bool ff_vive_rtmp_write_skip(uint64_t ref,uint64_t n){((RTMPWrite *)(uintptr_t)ref)->rt->skip_bytes=n;return true;}
bool ff_vive_rtmp_write_header_used(uint64_t ref,uint64_t n){((RTMPWrite *)(uintptr_t)ref)->rt->flv_header_bytes=n;return true;}
bool ff_vive_rtmp_write_size(uint64_t ref,uint64_t n){((RTMPWrite *)(uintptr_t)ref)->rt->flv_size=n;return true;}
bool ff_vive_rtmp_fresh_header(uint64_t ref,uint64_t channel,uint64_t *status)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    int ret=ff_rtmp_check_alloc_array(&rt->prev_pkt[1],&rt->nb_prev_pkt[1],channel);
    if (ret>=0) rt->prev_pkt[1][channel].channel_id=0;
    *status=ret;return true;
}
bool ff_vive_rtmp_create_payload(uint64_t ref,uint64_t channel,uint64_t type,uint64_t stamp,uint64_t size,uint64_t *status)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    int ret=ff_rtmp_packet_create(&rt->out_pkt,channel,type,stamp,size);
    if (ret>=0) { rt->out_pkt.extra=rt->listen ? rt->nb_streamid:rt->stream_id; rt->flv_data=rt->out_pkt.data; }
    *status=ret;return true;
}
bool ff_vive_rtmp_copy_payload(uint64_t ref,const uint8_t *src,size_t n)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    if (n) memcpy(rt->flv_data+rt->flv_off,src,n); rt->flv_off+=n;return true;
}
bool ff_vive_rtmp_needs_frame(uint64_t ref,uint64_t *yes)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    return vive_rtmp_frame_name(rt->flv_data,rt->flv_size,yes);
}
bool ff_vive_rtmp_prepend_frame(uint64_t ref,uint64_t *status)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;
    int ret=av_reallocp(&rt->out_pkt.data,rt->out_pkt.size+16);
    if (ret<0) rt->flv_size=rt->flv_off=rt->flv_header_bytes=0;
    else {
        uint8_t *at=rt->out_pkt.data;
        memmove(at+16,at,rt->out_pkt.size);
        rt->out_pkt.size+=16;
        ff_amf_write_string(&at,"@setDataFrame");
    }
    *status=ret;return true;
}
bool ff_vive_rtmp_send_payload(uint64_t ref,uint64_t *status)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt; *status=rtmp_send_packet(rt,&rt->out_pkt,0);return true;
}
bool ff_vive_rtmp_write_finished(uint64_t ref)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;rt->flv_size=rt->flv_off=rt->flv_header_bytes=0;rt->flv_nb_packets++;return true;
}
bool ff_vive_rtmp_start_flush(uint64_t ref){((RTMPWrite *)(uintptr_t)ref)->rt->flv_nb_packets=0;return true;}
bool ff_vive_rtmp_poll_peer(uint64_t ref,uint64_t *status,uint64_t *byte)
{
    RTMPContext *rt=((RTMPWrite *)(uintptr_t)ref)->rt;uint8_t c=0;
    rt->stream->flags |= AVIO_FLAG_NONBLOCK;*status=ffurl_read(rt->stream,&c,1);
    rt->stream->flags &= ~AVIO_FLAG_NONBLOCK;*byte=c;return true;
}
bool ff_vive_rtmp_read_peer(uint64_t ref,uint64_t byte,uint64_t *status)
{
    RTMPWrite *j=(RTMPWrite *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    *status=ff_rtmp_packet_read_internal(rt->stream,&j->reply,rt->in_chunk_size,&rt->prev_pkt[0],&rt->nb_prev_pkt[0],byte);
    return true;
}
bool ff_vive_rtmp_parse_peer(uint64_t ref,uint64_t *status)
{
    RTMPWrite *j=(RTMPWrite *)(uintptr_t)ref;*status=rtmp_parse_result(j->s,j->rt,&j->reply);return true;
}
bool ff_vive_rtmp_release_peer(uint64_t ref){ff_rtmp_packet_destroy(&((RTMPWrite *)(uintptr_t)ref)->reply);return true;}
static int rtmp_write(URLContext *s,const uint8_t *src,int n)
{
    RTMPContext *rt=s->priv_data;RTMPWrite j={.s=s,.rt=rt};uint64_t status;
    return vive_rtmp_write_media((uintptr_t)&j,src,n,rt->flv_header,sizeof(rt->flv_header),rt->flush_interval,AVERROR(EAGAIN),&status) ? (int)status:AVERROR_BUG;
}

typedef struct RTMPPlayback { URLContext *s; RTMPContext *rt; int stream,flags; } RTMPPlayback;

bool ff_vive_rtmp_send_seek(uint64_t ref,uint64_t timestamp,uint64_t *status)
{
    RTMPPlayback *j=(RTMPPlayback *)(uintptr_t)ref;*status=gen_seek(j->s,j->rt,(int64_t)timestamp);return true;
}
bool ff_vive_rtmp_seek_sent(uint64_t ref)
{
    RTMPContext *rt=((RTMPPlayback *)(uintptr_t)ref)->rt;rt->flv_off=rt->flv_size;rt->state=STATE_SEEKING;return true;
}
bool ff_vive_rtmp_send_pause(uint64_t ref,uint64_t paused,uint64_t *status)
{
    RTMPPlayback *j=(RTMPPlayback *)(uintptr_t)ref;*status=gen_pause(j->s,j->rt,paused,j->rt->last_timestamp);return true;
}
bool ff_vive_rtmp_seek_notice(uint64_t ref,uint64_t phase,uint64_t stamp)
{
    RTMPPlayback *j=(RTMPPlayback *)(uintptr_t)ref;
    av_log(j->s,phase ? AV_LOG_ERROR:AV_LOG_DEBUG,phase ? "Unable to send seek command on stream index %d at timestamp %"PRId64" with flags %08x\n":"Seek on stream index %d at timestamp %"PRId64" with flags %08x\n",j->stream,(int64_t)stamp,j->flags);return true;
}
bool ff_vive_rtmp_pause_notice(uint64_t ref,uint64_t phase)
{
    RTMPPlayback *j=(RTMPPlayback *)(uintptr_t)ref;
    av_log(j->s,phase ? AV_LOG_ERROR:AV_LOG_DEBUG,phase ? "Unable to send pause command at timestamp %d\n":"Pause at timestamp %d\n",j->rt->last_timestamp);return true;
}
static int64_t rtmp_seek(void *opaque,int stream_index,int64_t stamp,int flags)
{
    URLContext *s=opaque;RTMPPlayback j={s,s->priv_data,stream_index,flags};uint64_t status;
    return vive_rtmp_seek_media((uintptr_t)&j,stamp,&status) ? (int64_t)status:AVERROR_BUG;
}
static int rtmp_pause(void *opaque,int paused)
{
    URLContext *s=opaque;RTMPPlayback j={.s=s,.rt=s->priv_data};uint64_t status;
    return vive_rtmp_pause_media((uintptr_t)&j,paused,&status) ? (int)status:AVERROR_BUG;
}
bool ff_vive_rtmp_discard_output(uint64_t ref)
{
    RTMPContext *rt=((URLContext *)(uintptr_t)ref)->priv_data;rt->flv_data=NULL;
    if (rt->out_pkt.size) ff_rtmp_packet_destroy(&rt->out_pkt);
    return true;
}
bool ff_vive_rtmp_shutdown_command(uint64_t ref,uint64_t type,uint64_t *status)
{
    URLContext *s=(URLContext *)(uintptr_t)ref;RTMPContext *rt=s->priv_data;
    *status=type==2 ? gen_fcunpublish_stream(s,rt):gen_delete_stream(s,rt);return true;
}
bool ff_vive_rtmp_release_session(uint64_t ref)
{
    RTMPContext *rt=((URLContext *)(uintptr_t)ref)->priv_data;
    for(int i=0;i<2;i++) {
        for(int j=0;j<rt->nb_prev_pkt[i];j++) ff_rtmp_packet_destroy(&rt->prev_pkt[i][j]);
        av_freep(&rt->prev_pkt[i]);
    }
    free_tracked_methods(rt);av_freep(&rt->flv_data);ffurl_closep(&rt->stream);return true;
}
static int rtmp_close(URLContext *s)
{
    RTMPContext *rt=s->priv_data;uint64_t status;
    return vive_rtmp_close_session((uintptr_t)s,rt->is_input,rt->state,&status) ? (int)status:AVERROR_BUG;
}
