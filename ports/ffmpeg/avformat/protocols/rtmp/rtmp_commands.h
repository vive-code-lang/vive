/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPCommand { URLContext *s; RTMPContext *rt; const char *path; RTMPPacket p; uint8_t *at; } RTMPCommand;
bool ff_vive_rtmp_command_packet(uint64_t ref,uint64_t channel,uint64_t type,uint64_t time,uint64_t size,uint64_t *status)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;
    *status=ff_rtmp_packet_create(&c->p,channel,type,time,size); c->at=c->p.data;
    return true;
}
bool ff_vive_rtmp_command_text(uint64_t ref,const uint8_t *text,size_t n)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;
    bytestream_put_byte(&c->at,AMF_DATA_TYPE_STRING); bytestream_put_be16(&c->at,n);
    bytestream_put_buffer(&c->at,text,n); return true;
}
bool ff_vive_rtmp_command_path(uint64_t ref)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;ff_amf_write_string(&c->at,c->path);return true;
}
bool ff_vive_rtmp_command_decimal(uint64_t ref,uint64_t v)
{
    ff_amf_write_number(&((RTMPCommand *)(uintptr_t)ref)->at,(double)(int64_t)v);return true;
}
bool ff_vive_rtmp_command_bool(uint64_t ref,uint64_t v)
{
    ff_amf_write_bool(&((RTMPCommand *)(uintptr_t)ref)->at,v);return true;
}
bool ff_vive_rtmp_command_null(uint64_t ref) { ff_amf_write_null(&((RTMPCommand *)(uintptr_t)ref)->at);return true; }
bool ff_vive_rtmp_command_extra(uint64_t ref,uint64_t stream) { ((RTMPCommand *)(uintptr_t)ref)->p.extra=stream;return true; }
bool ff_vive_rtmp_transaction(uint64_t ref,uint64_t *sequence) { *sequence=++((RTMPCommand *)(uintptr_t)ref)->rt->nb_invokes;return true; }
bool ff_vive_rtmp_transmit(uint64_t ref,uint64_t tracked,uint64_t *status)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;*status=rtmp_send_packet(c->rt,&c->p,tracked);return true;
}
bool ff_vive_rtmp_command_word(uint64_t ref,uint64_t width,uint64_t value)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;
    if (width==2) bytestream_put_be16(&c->at,value);
    else bytestream_put_be32(&c->at,value);
    return true;
}
bool ff_vive_rtmp_command_proof(uint64_t ref)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;memcpy(c->at,c->rt->swfverification,42);return true;
}
bool ff_vive_rtmp_command_log(uint64_t ref,uint64_t code,uint64_t value)
{
    RTMPCommand *c=(RTMPCommand *)(uintptr_t)ref;
    switch(code) {
    case 0: av_log(c->s,AV_LOG_DEBUG,"Releasing stream...\n");break;
    case 1: av_log(c->s,AV_LOG_DEBUG,"FCPublish stream...\n");break;
    case 2: av_log(c->s,AV_LOG_DEBUG,"UnPublishing stream...\n");break;
    case 3: av_log(c->s,AV_LOG_DEBUG,"Creating stream...\n");break;
    case 4: av_log(c->s,AV_LOG_DEBUG,"Deleting stream...\n");break;
    case 7: av_log(c->s,AV_LOG_DEBUG,"Sending play command for '%s'\n",c->path);break;
    case 8: av_log(c->s,AV_LOG_DEBUG,"Sending seek command for timestamp %"PRId64"\n",(int64_t)value);break;
    case 9: av_log(c->s,AV_LOG_DEBUG,"Sending pause command for timestamp %d\n",(int)value);break;
    case 10: av_log(c->s,AV_LOG_DEBUG,"Sending publish command for '%s'\n",c->path);break;
    case 11: av_log(c->s,AV_LOG_ERROR,"Too short ping packet (%d)\n",(int)value);break;
    case 12: av_log(c->s,AV_LOG_DEBUG,"Sending SWF verification...\n");break;
    }
    return true;
}
static int send_command(URLContext *s,RTMPContext *rt,int kind,const char *path,int pause,int64_t timestamp,RTMPPacket *ping)
{
    RTMPCommand c={.s=s,.rt=rt,.path=path};
    uint64_t status;
    return vive_rtmp_command((uintptr_t)&c,kind,path ? strlen(path) : 0,rt->stream_id,rt->live,pause,timestamp,rt->client_buffer_time,
                             rt->max_sent_unacked,rt->bytes_read,ping ? ping->size : 0,ping&&ping->size>=6 ? AV_RB32(ping->data+2) : 0,
                             AVERROR_INVALIDDATA,&status) ? (int)status:AVERROR_BUG;
}
static int gen_fcunpublish_stream(URLContext *s,RTMPContext *rt)
{
    return send_command(s,rt,2,rt->playpath,0,0,NULL);
}
static int gen_delete_stream(URLContext *s,RTMPContext *rt)
{
    return send_command(s,rt,4,NULL,0,0,NULL);
}
static int gen_seek(URLContext *s,RTMPContext *rt,int64_t stamp)
{
    return send_command(s,rt,8,NULL,0,stamp,NULL);
}
static int gen_pause(URLContext *s,RTMPContext *rt,int pause,uint32_t stamp)
{
    return send_command(s,rt,9,NULL,pause,stamp,NULL);
}
static int gen_pong(URLContext *s,RTMPContext *rt,RTMPPacket *ping)
{
    return send_command(s,rt,11,NULL,0,ping->timestamp,ping);
}
static int gen_swf_verification(URLContext *s,RTMPContext *rt)
{
    return send_command(s,rt,12,NULL,0,0,NULL);
}
static int gen_check_bw(URLContext *s,RTMPContext *rt)
{
    return send_command(s,rt,14,NULL,0,0,NULL);
}
static int gen_bytes_read(URLContext *s,RTMPContext *rt,uint32_t stamp)
{
    return send_command(s,rt,16,NULL,0,stamp,NULL);
}
