/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPInvoke { URLContext *s; RTMPContext *rt; RTMPPacket *p; uint8_t desc[256]; } RTMPInvoke;
static int send_invoke_response(URLContext *,RTMPPacket *);
static int read_number_result(RTMPPacket *p,double *out)
{
    uint64_t ret,bits;
    if(!vive_rtmp_numeric_result(p->data,p->size,AVERROR_INVALIDDATA,&ret,&bits))return AVERROR_BUG;
    if((int)ret>=0)*out=av_int2double(bits);
    return (int)ret;
}
bool ff_vive_rtmp_follow(uint64_t ref,uint64_t code,uint64_t sub,uint64_t *result)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;
    const char *path=code==15&&sub?j->rt->subscribe:j->rt->playpath;
    *result=send_command(j->s,j->rt,code,path,0,0,NULL);return true;
}
bool ff_vive_rtmp_number_response(uint64_t ref,uint64_t duration)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;double n;
    if(read_number_result(j->p,&n)) av_log(j->s,AV_LOG_WARNING,"Unexpected reply on %s()\n",duration?"getStreamLength":"connect");
    else if(duration)j->rt->duration=n;
    else j->rt->stream_id=n;
    return true;
}
bool ff_vive_rtmp_description(uint64_t ref,uint64_t *found)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;
    *found=j->p->size>=9&&ff_amf_get_field_value(j->p->data+9,j->p->data+j->p->size,(const uint8_t *)"description",j->desc,sizeof(j->desc))==0;
    return true;
}
bool ff_vive_rtmp_auth_failure(uint64_t ref,uint64_t *result)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;*result=handle_connect_error(j->s,(const char *)j->desc);return true;
}
bool ff_vive_rtmp_invoke_retry(uint64_t ref){((RTMPInvoke *)(uintptr_t)ref)->rt->do_reconnect=1;return true;}
bool ff_vive_rtmp_report_error(uint64_t ref,uint64_t level)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;static const int levels[]={AV_LOG_ERROR,AV_LOG_WARNING,AV_LOG_DEBUG,AV_LOG_VERBOSE};
    av_log(j->s,levels[level],"Server error: %s\n",j->desc);return true;
}
static int rtmp_tracked_reply(RTMPInvoke *j,int error)
{
    char *name=NULL;uint64_t result;int ret=find_tracked_method(j->s,j->p,error?9:10,&name);
    if(ret<0)return ret;
    size_t n=name?strlen(name):0;
    bool ok=error?vive_rtmp_invoke_failure((uintptr_t)j,(const uint8_t *)name,n,j->rt->live,AVERROR_UNKNOWN,&result):
                  vive_rtmp_result((uintptr_t)j,(const uint8_t *)name,n,j->rt->is_input,j->rt->live,j->rt->subscribe!=NULL,&result);
    av_free(name);return ok?(int)result:AVERROR_BUG;
}
static int handle_invoke_status(URLContext *s,RTMPPacket *p)
{
    RTMPContext *rt=s->priv_data;uint8_t text[256];uint64_t state;
    if(p->size<RTMP_HEADER)return 1;
    const uint8_t *at=p->data+RTMP_HEADER,*end=p->data+p->size;
    for(int i=0;i<2;i++){int n=ff_amf_tag_size(at,end);if(n<0)return 1;at+=n;}
    if(!ff_amf_get_field_value(at,end,(const uint8_t *)"level",text,sizeof(text))&&!strcmp((const char *)text,"error")){
        int ret=ff_amf_get_field_value(at,end,(const uint8_t *)"description",text,sizeof(text));
        if(ret||!text[0])ret=ff_amf_get_field_value(at,end,(const uint8_t *)"code",text,sizeof(text));
        if(!ret)av_log(s,AV_LOG_ERROR,"Server error: %s\n",text);
        return -1;
    }
    if(!ff_amf_get_field_value(at,end,(const uint8_t *)"code",text,sizeof(text))){
        if(!vive_rtmp_status_code(text,strlen((char *)text),&state))return AVERROR_BUG;
        if(state)rt->state=state;
    }
    return 0;
}
bool ff_vive_rtmp_invoke_action(uint64_t ref,uint64_t code,uint64_t *result)
{
    RTMPInvoke *j=(RTMPInvoke *)(uintptr_t)ref;
    switch(code){
    case 0:*result=rtmp_tracked_reply(j,1);break;
    case 1:*result=rtmp_tracked_reply(j,0);break;
    case 2:*result=handle_invoke_status(j->s,j->p);break;
    case 3:*result=gen_check_bw(j->s,j->rt);break;
    case 4:*result=send_invoke_response(j->s,j->p);break;
    }
    return true;
}
static int handle_invoke(URLContext *s,RTMPPacket *p)
{
    RTMPInvoke j={.s=s,.rt=s->priv_data,.p=p};uint64_t result;
    return vive_rtmp_invoke((uintptr_t)&j,p->data,p->size,&result)?(int)result:AVERROR_BUG;
}
