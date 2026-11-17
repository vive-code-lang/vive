/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>

typedef struct RTMPConnect { URLContext *s; RTMPContext *rt; uint8_t *at; } RTMPConnect;
bool ff_vive_rtmp_connect_field(uint64_t ref,const uint8_t *name,size_t n)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref;bytestream_put_be16(&c->at,n);
    if (n) bytestream_put_buffer(&c->at,name,n);return true;
}
bool ff_vive_rtmp_connect_text(uint64_t ref,const uint8_t *text,size_t n)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref;bytestream_put_byte(&c->at,AMF_DATA_TYPE_STRING);
    return ff_vive_rtmp_connect_field(ref,text,n);
}
bool ff_vive_rtmp_connect_value(uint64_t ref,uint64_t id)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref; RTMPContext *rt=c->rt;
    switch(id) {
    case 0:ff_amf_write_number(&c->at,++rt->nb_invokes);break;
    case 1:ff_amf_write_string2(&c->at,rt->app,rt->auth_params);break;
    case 2:ff_amf_write_string(&c->at,rt->flashver);break;
    case 3:ff_amf_write_string(&c->at,rt->swfurl);break;
    case 4:ff_amf_write_string(&c->at,rt->swfverify);break;
    case 5:ff_amf_write_string2(&c->at,rt->tcurl,rt->auth_params);break;
    case 6:ff_amf_write_string(&c->at,rt->pageurl);break;
    }
    return true;
}
bool ff_vive_rtmp_connect_number(uint64_t ref,uint64_t v){ff_amf_write_number(&((RTMPConnect *)(uintptr_t)ref)->at,(double)(int64_t)v);return true;}
bool ff_vive_rtmp_connect_bool(uint64_t ref,uint64_t v){ff_amf_write_bool(&((RTMPConnect *)(uintptr_t)ref)->at,v);return true;}
bool ff_vive_rtmp_connect_marker(uint64_t ref,uint64_t tag)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref;
    if(tag==AMF_DATA_TYPE_OBJECT_END) ff_amf_write_object_end(&c->at);
    else bytestream_put_byte(&c->at,tag);return true;
}
bool ff_vive_rtmp_connect_array(uint64_t ref,uint64_t n){ff_amf_write_array_start(&((RTMPConnect *)(uintptr_t)ref)->at,n);return true;}
bool ff_vive_rtmp_text_number(uint64_t ref,uint64_t start)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref;ff_amf_write_number(&c->at,strtod(c->rt->conn+start,NULL));return true;
}
bool ff_vive_rtmp_connect_error(uint64_t ref,uint64_t error,uint64_t at)
{
    RTMPConnect *c=(RTMPConnect *)(uintptr_t)ref;
    if(error==0) av_log(c->s,AV_LOG_ERROR,"Malformed rtmp_enhanched_codecs, should be of the form hvc1[,av01][,vp09][,vvc1][,...]\n");
    else if(error==1) av_log(c->s,AV_LOG_ERROR,"Unsupported codec fourcc, %.*s\n",4,c->rt->enhanced_codecs+at);
    else av_log(c->s,AV_LOG_ERROR,"Invalid AMF parameter: %s\n",c->rt->conn+at);
    return true;
}
static int gen_connect(URLContext *s, RTMPContext *rt)
{
    RTMPPacket pkt;
    int amount=4096+APP_MAX_LENGTH+2*strlen(rt->auth_params)+strlen(rt->flashver)+zstrlen(rt->enhanced_codecs)/5*7
               +zstrlen(rt->swfurl)+zstrlen(rt->swfverify)+zstrlen(rt->tcurl)+zstrlen(rt->pageurl)+zstrlen(rt->conn)*3;
    int ret=ff_rtmp_packet_create(&pkt,RTMP_SYSTEM_CHANNEL,RTMP_PT_INVOKE,0,amount);
    if (ret<0) return ret;
    RTMPConnect c={s,rt,pkt.data};uint64_t status;
    bool ok=vive_rtmp_connect_object((uintptr_t)&c,(const uint8_t *)rt->enhanced_codecs,zstrlen(rt->enhanced_codecs),
                                    (uint8_t *)rt->conn,zstrlen(rt->conn),rt->enhanced_codecs!=NULL,rt->is_input,
                                    rt->swfurl!=NULL,rt->swfverify!=NULL,rt->pageurl!=NULL,AVERROR(EINVAL),AVERROR_PATCHWELCOME,&status);
    if (!ok || (int)status<0) {ff_rtmp_packet_destroy(&pkt);return ok?(int)status:AVERROR_BUG;}
    pkt.size=c.at-pkt.data;return rtmp_send_packet(rt,&pkt,1);
}
