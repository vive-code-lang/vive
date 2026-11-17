/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPReply {
    URLContext *s;
    RTMPContext *rt;
    RTMPPacket packet,*source;
    uint8_t *at;
    GetByteContext reader;
    double sequence;
    char method[64],filename[128];
} RTMPReply;
bool ff_vive_rtmp_reply_packet(uint64_t ref,uint64_t channel,uint64_t type,uint64_t size,uint64_t *status)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    *status=ff_rtmp_packet_create(&j->packet,channel,type,0,size);j->at=j->packet.data;return true;
}
bool ff_vive_rtmp_reply_string(uint64_t ref,const uint8_t *text,size_t n)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    bytestream_put_byte(&j->at,AMF_DATA_TYPE_STRING);bytestream_put_be16(&j->at,n);
    if(n)bytestream_put_buffer(&j->at,text,n);return true;
}
bool ff_vive_rtmp_reply_field(uint64_t ref,const uint8_t *text,size_t n)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;bytestream_put_be16(&j->at,n);
    if(n)bytestream_put_buffer(&j->at,text,n);return true;
}
bool ff_vive_rtmp_reply_num(uint64_t ref,uint64_t value){ff_amf_write_number(&((RTMPReply *)(uintptr_t)ref)->at,(double)(int64_t)value);return true;}
bool ff_vive_rtmp_reply_sequence(uint64_t ref){RTMPReply *j=(RTMPReply *)(uintptr_t)ref;ff_amf_write_number(&j->at,j->sequence);return true;}
bool ff_vive_rtmp_reply_word(uint64_t ref,uint64_t len,uint64_t value)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    if(len==1)bytestream_put_byte(&j->at,value);else if(len==2)bytestream_put_be16(&j->at,value);else bytestream_put_be32(&j->at,value);
    return true;
}
bool ff_vive_rtmp_reply_mark(uint64_t ref,uint64_t tag)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;if(tag==9)ff_amf_write_object_end(&j->at);else bytestream_put_byte(&j->at,tag);return true;
}
bool ff_vive_rtmp_reply_post(uint64_t ref,uint64_t *status)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    j->packet.size=j->at-j->packet.data;*status=ff_rtmp_packet_write(rt->stream,&j->packet,rt->out_chunk_size,&rt->prev_pkt[1],&rt->nb_prev_pkt[1]);
    ff_rtmp_packet_destroy(&j->packet);return true;
}
bool ff_vive_rtmp_reply_extra(uint64_t ref){RTMPReply *j=(RTMPReply *)(uintptr_t)ref;j->packet.extra=j->source->extra;return true;}
bool ff_vive_rtmp_reply_file(uint64_t ref,uint64_t description)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    if(description)ff_amf_write_string2(&j->at,j->filename," is now published");
    else ff_amf_write_string(&j->at,j->filename);return true;
}
bool ff_vive_rtmp_new_stream(uint64_t ref,uint64_t next){((RTMPReply *)(uintptr_t)ref)->rt->nb_streamid=next;return true;}
bool ff_vive_rtmp_next_command(uint64_t ref,uint64_t *result,uint64_t *kind)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;RTMPContext *rt=j->rt;
    *result=ff_rtmp_packet_read(rt->stream,j->source,rt->in_chunk_size,&rt->prev_pkt[0],&rt->nb_prev_pkt[0]);*kind=j->source->type;
#ifdef DEBUG
    if((int)*result>=0)ff_rtmp_packet_dump(j->s,j->source);
#endif
    return true;
}
bool ff_vive_rtmp_process_control(uint64_t ref,uint64_t type,uint64_t *result)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    *result=type==1?handle_chunk_size(j->s,j->source):type==5?handle_window_ack_size(j->s,j->source):handle_set_peer_bw(j->s,j->source);
    return true;
}
bool ff_vive_rtmp_drop_incoming(uint64_t ref){ff_rtmp_packet_destroy(((RTMPReply *)(uintptr_t)ref)->source); return true;}
bool ff_vive_rtmp_server_log(uint64_t ref,uint64_t event)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;
    switch(event){
    case 0:av_log(j->s,AV_LOG_ERROR,"received abort message\n");break;
    case 1:av_log(j->s,AV_LOG_TRACE,"received acknowledgement\n");break;
    case 2:av_log(j->s,AV_LOG_ERROR,"Unknown control message type (%d)\n",j->source->type);break;
    case 3:av_log(j->s,AV_LOG_ERROR,"Unable to read command string\n");break;
    case 4:av_log(j->s,AV_LOG_ERROR,"Expecting connect, got %s\n",j->method);break;
    case 5:av_log(j->s,AV_LOG_WARNING,"SeqNum not found\n");break;
    }
    return true;
}
bool ff_vive_rtmp_first_cmd(uint64_t ref,uint64_t *result,uint64_t *connect)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;int n;
    bytestream2_init(&j->reader,j->source->data,j->source->size);
    *result=ff_amf_read_string(&j->reader,(uint8_t *)j->method,sizeof(j->method),&n);
    *connect=!strcmp(j->method,"connect");return true;
}
bool ff_vive_rtmp_read_seq(uint64_t ref,uint64_t *result)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;*result=ff_amf_read_number(&j->reader,&j->sequence);return true;
}
bool ff_vive_rtmp_read_null(uint64_t ref,uint64_t *result){*result=ff_amf_read_null(&((RTMPReply *)(uintptr_t)ref)->reader);return true;}
bool ff_vive_rtmp_check_app(uint64_t ref)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;uint8_t app[256];
    if(ff_amf_get_field_value(j->reader.buffer,j->reader.buffer_end,(const uint8_t *)"app",app,sizeof(app)))av_log(j->s,AV_LOG_WARNING,"App field not found in connect\n");
    else if(strcmp((char *)app,j->rt->app))av_log(j->s,AV_LOG_WARNING,"App field don't match up: %s <-> %s\n",app,j->rt->app);
    return true;
}
bool ff_vive_rtmp_read_filename(uint64_t ref,uint64_t *result)
{
    RTMPReply *j=(RTMPReply *)(uintptr_t)ref;int n;
    int ret=ff_amf_read_string(&j->reader,(uint8_t *)j->filename,sizeof(j->filename),&n);
    if(ret)av_log(j->s,AV_LOG_ERROR,ret==AVERROR(EINVAL)?"Unable to parse stream name - name too long?\n":"Unable to parse stream name\n");
    else if(j->s->filename){
        const char *slash=strrchr(j->s->filename,'/');
        if(!slash)av_log(j->s,AV_LOG_WARNING,"Unable to find / in url %s, bad format\n",j->s->filename);
        else if(strcmp(slash+1,j->filename))av_log(j->s,AV_LOG_WARNING,"Unexpected stream %s, expecting %s\n",j->filename,slash+1);
    }
    *result=ret;return true;
}
bool ff_vive_rtmp_server_state(uint64_t ref,uint64_t state){((RTMPReply *)(uintptr_t)ref)->rt->state=state;return true;}
static int read_connect(URLContext *s,RTMPContext *rt)
{
    RTMPPacket p={0};RTMPReply j={.s=s,.rt=rt,.source=&p};uint64_t result;
    return vive_rtmp_server_connect((uintptr_t)&j,rt->max_sent_unacked,rt->out_chunk_size,AVERROR_INVALIDDATA,AVERROR_UNKNOWN,&result)?(int)result:AVERROR_BUG;
}
static int send_invoke_response(URLContext *s,RTMPPacket *p)
{
    RTMPReply j={.s=s,.rt=s->priv_data,.source=p};uint64_t result,ret,ignored;
    ff_vive_rtmp_first_cmd((uintptr_t)&j,&ret,&ignored);
    if((int)ret){av_log(s,AV_LOG_ERROR,"Error in PT_INVOKE\n");return AVERROR_INVALIDDATA;}
    return vive_rtmp_server_invoke((uintptr_t)&j,(const uint8_t *)j.method,strlen(j.method),j.rt->nb_streamid,AVERROR_INVALIDDATA,&result)?(int)result:AVERROR_BUG;
}
