/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>

typedef struct RTMPOpen {
    URLContext *s;
    RTMPContext *rt;
    AVDictionary **opts;
    char scheme[8],host[256],path[1024],auth[100],lower[2048];
    int port;
} RTMPOpen;
bool ff_vive_rtmp_set_mode(uint64_t ref,uint64_t listen,uint64_t input)
{
    RTMPContext *rt=((RTMPOpen *)(uintptr_t)ref)->rt;rt->listen=listen;rt->is_input=input;return true;
}
bool ff_vive_rtmp_user(uint64_t ref,uint64_t colon)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;
    j->auth[colon]=0;av_strlcpy(j->rt->username,j->auth,sizeof(j->rt->username));
    av_strlcpy(j->rt->password,j->auth+colon+1,sizeof(j->rt->password));return true;
}
bool ff_vive_rtmp_route_note(uint64_t ref,uint64_t event)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;
    if (event) av_log(j->s,AV_LOG_ERROR,"rtmp_listen not available for %s\n",j->scheme);
    else av_log(j->s,AV_LOG_WARNING,"Detected librtmp style URL parameters, these aren't supported by the libavformat internal RTMP handler currently enabled. See the documentation for the correct way to pass parameters.\n");
    return true;
}
bool ff_vive_rtmp_route_port(uint64_t ref,uint64_t type,uint64_t port,uint64_t listen,uint64_t timeout,uint64_t nodelay,uint64_t tunneled)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref; j->port=(int)port;
    static const char *const transport[]={"tcp","ffrtmphttp","tls","ffrtmpcrypt"};
    if (tunneled) av_dict_set(j->opts,type==1?"ffrtmphttp_tls":"ffrtmpcrypt_tunneling","1",AV_DICT_MATCH_CASE);
    if (type==3) j->rt->encrypted=1;
    if (type==0 && listen) ff_url_join(j->lower,sizeof(j->lower),"tcp",NULL,j->host,j->port,"?listen&listen_timeout=%d&tcp_nodelay=%d",(int)timeout,(int)nodelay);
    else if (type==0) ff_url_join(j->lower,sizeof(j->lower),"tcp",NULL,j->host,j->port,"?tcp_nodelay=%d",(int)nodelay);
    else ff_url_join(j->lower,sizeof(j->lower),transport[type],NULL,j->host,j->port,NULL);
    return true;
}
bool ff_vive_rtmp_lower_start(uint64_t ref,uint64_t *status)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;URLContext *s=j->s;
    int ret=ffurl_open_whitelist(&j->rt->stream,j->lower,AVIO_FLAG_READ_WRITE,&s->interrupt_callback,j->opts,s->protocol_whitelist,s->protocol_blacklist,s);
    if (ret<0) av_log(s,AV_LOG_ERROR,"Cannot open connection %s\n",j->lower);
    *status=ret;return true;
}
bool ff_vive_rtmp_swf_hash(uint64_t ref,uint64_t *status)
{ *status=rtmp_calc_swfhash(((RTMPOpen *)(uintptr_t)ref)->s);return true; }
bool ff_vive_rtmp_set_phase(uint64_t ref,uint64_t phase)
{
    RTMPContext *rt=((RTMPOpen *)(uintptr_t)ref)->rt;rt->state=phase;
    if (phase==STATE_HANDSHAKED) rt->in_chunk_size=rt->out_chunk_size=128;
    return true;
}
bool ff_vive_rtmp_handshake(uint64_t ref,uint64_t listen,uint64_t *status)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;
    *status=listen?rtmp_server_handshake(j->s,j->rt):rtmp_handshake(j->s,j->rt);return true;
}
bool ff_vive_rtmp_names(uint64_t ref,uint64_t *status)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    uint8_t app[APP_MAX_LENGTH],play[sizeof(j->path)+5];
    if (!vive_rtmp_names((const uint8_t *)j->path,strlen(j->path),rt->app!=NULL,app,sizeof(app),play,sizeof(play))) return false;
    if (rt->app && strlen(rt->app)>=APP_MAX_LENGTH) { *status=AVERROR(EINVAL); return true; }
    if ((!rt->app && !(rt->app=av_strdup((char *)app))) || (!rt->playpath && !(rt->playpath=av_strdup((char *)play)))) {
        *status=AVERROR(ENOMEM);return true;
    }
    if (!rt->tcurl) {
        if (!(rt->tcurl=av_malloc(TCURL_MAX_LENGTH))) { *status=AVERROR(ENOMEM); return true; }
        ff_url_join(rt->tcurl,TCURL_MAX_LENGTH,j->scheme,NULL,j->host,j->port,"/%s",rt->app);
    }
    if (!rt->flashver) {
        if (!(rt->flashver=av_malloc(FLASHVER_MAX_LENGTH))) { *status=AVERROR(ENOMEM);return true; }
        if (rt->is_input) snprintf(rt->flashver,FLASHVER_MAX_LENGTH,"%s %d,%d,%d,%d",RTMP_CLIENT_PLATFORM,RTMP_CLIENT_VER1,RTMP_CLIENT_VER2,RTMP_CLIENT_VER3,RTMP_CLIENT_VER4);
        else snprintf(rt->flashver,FLASHVER_MAX_LENGTH,"FMLE/3.0 (compatible; %s)",LIBAVFORMAT_IDENT);
    }
    *status=(strlen(rt->flashver)>FLASHVER_MAX_LENGTH || strlen(rt->tcurl)>TCURL_MAX_LENGTH) ? AVERROR(EINVAL):0;
    return true;
}
bool ff_vive_rtmp_session_reset(uint64_t ref)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    rt->receive_report_size=1048576;rt->bytes_read=rt->last_bytes_read=0;
    rt->has_audio=rt->has_video=rt->received_metadata=0;rt->max_sent_unacked=2500000;rt->duration=0;
    av_log(j->s,AV_LOG_DEBUG,"Proto = %s, path = %s, app = %s, fname = %s\n",j->scheme,j->path,rt->app,rt->playpath);return true;
}
bool ff_vive_rtmp_exchange_connect(uint64_t ref,uint64_t listen,uint64_t *status)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;*status=listen ? read_connect(j->s,j->rt):gen_connect(j->s,j->rt);return true;
}
bool ff_vive_rtmp_get_message(uint64_t ref,uint64_t header,uint64_t *status)
{ *status=get_packet(((RTMPOpen *)(uintptr_t)ref)->s,header);return true; }
bool ff_vive_rtmp_reconnecting(uint64_t ref,uint64_t *yes)
{ *yes=((RTMPOpen *)(uintptr_t)ref)->rt->do_reconnect;return true; }
bool ff_vive_rtmp_restart(uint64_t ref)
{
    RTMPContext *rt=((RTMPOpen *)(uintptr_t)ref)->rt;ffurl_closep(&rt->stream);
    rt->do_reconnect=rt->nb_invokes=0;
    for (int i=0;i<2;i++) if (rt->nb_prev_pkt[i]) memset(rt->prev_pkt[i],0,sizeof(**rt->prev_pkt)*rt->nb_prev_pkt[i]);
    free_tracked_methods(rt);return true;
}
bool ff_vive_rtmp_media_start(uint64_t ref,uint64_t input,uint64_t *status)
{
    RTMPContext *rt=((RTMPOpen *)(uintptr_t)ref)->rt;
    *status=0;
    if (input) {
        rt->flv_size=13;int ret=av_reallocp(&rt->flv_data,rt->flv_size);
        if (ret<0) { *status=ret;return true; }
        memcpy(rt->flv_data,"FLV\1\0\0\0\0\011\0\0\0\0",13);
    } else { rt->flv_size=0;rt->flv_data=NULL;rt->skip_bytes=13; }
    rt->flv_off=0;return true;
}
bool ff_vive_rtmp_stream_flags(uint64_t ref,uint64_t *audio,uint64_t *video,uint64_t *meta,uint64_t *duration)
{
    RTMPContext *rt=((RTMPOpen *)(uintptr_t)ref)->rt;
    *audio=rt->has_audio;*video=rt->has_video;*meta=rt->received_metadata;*duration=rt->duration>0;return true;
}
bool ff_vive_rtmp_flv_flags(uint64_t ref,uint64_t mask){((RTMPOpen *)(uintptr_t)ref)->rt->flv_data[4]|=mask;return true;}
bool ff_vive_rtmp_duration_header(uint64_t ref,uint64_t *status){*status=inject_fake_duration_metadata(((RTMPOpen *)(uintptr_t)ref)->rt);return true;}
bool ff_vive_rtmp_session_ready(uint64_t ref)
{
    RTMPOpen *j=(RTMPOpen *)(uintptr_t)ref;j->s->max_packet_size=j->rt->stream->max_packet_size;j->s->is_streamed=1;return true;
}
bool ff_vive_rtmp_session_abort(uint64_t ref){rtmp_close(((RTMPOpen *)(uintptr_t)ref)->s);return true;}

static int rtmp_open(URLContext *s,const char *uri,int flags,AVDictionary **opts)
{
    RTMPOpen j={.s=s,.rt=s->priv_data,.opts=opts};RTMPContext *rt=j.rt;uint64_t status;
    av_url_split(j.scheme,sizeof(j.scheme),j.auth,sizeof(j.auth),j.host,sizeof(j.host),&j.port,j.path,sizeof(j.path),s->filename);
    return vive_rtmp_open_session((uintptr_t)&j,(const uint8_t *)j.scheme,strlen(j.scheme),(const uint8_t *)j.auth,strlen(j.auth),
                                  (uint8_t *)j.path,strlen(j.path),j.port,flags,rt->listen,rt->listen_timeout,rt->tcp_nodelay,
                                  rt->swfverify!=NULL,AVERROR(EINVAL),AVERROR(EAGAIN),&status) ?(int)status:AVERROR_BUG;
}
