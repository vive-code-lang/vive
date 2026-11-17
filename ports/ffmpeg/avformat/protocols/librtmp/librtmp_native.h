/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_external_rtmp.h>

typedef struct ViveLibRTMP { URLContext *h;LibRTMPContext *ctx;const char *const *values; } ViveLibRTMP;
static void rtmp_log(int level,const char *fmt,va_list args)
{
    uint64_t avlevel;
    if(!vive_librtmp_log_level(level,1,&avlevel))return;
    av_vlog(NULL,avlevel,fmt,args);av_log(NULL,avlevel,"\n");
}
bool ff_vive_librtmp_put(uint64_t ref,const uint8_t *p,size_t n)
{
    LibRTMPContext *ctx=((ViveLibRTMP *)(uintptr_t)ref)->ctx;
    if(n)av_bprint_append_data(&ctx->filename,(const char *)p,n);
    return true;
}
bool ff_vive_librtmp_val(uint64_t ref,uint64_t id)
{
    ViveLibRTMP *j=(ViveLibRTMP *)(uintptr_t)ref;
    const char *s=j->values[id];av_bprint_append_data(&j->ctx->filename,s,strlen(s));
    return true;
}
bool ff_vive_librtmp_full(uint64_t ref,uint64_t *valid){*valid=av_bprint_is_complete(&((ViveLibRTMP *)(uintptr_t)ref)->ctx->filename);return true;}
bool ff_vive_librtmp_setup(uint64_t ref,uint64_t *ok)
{
    LibRTMPContext *c=((ViveLibRTMP *)(uintptr_t)ref)->ctx;RTMP_Init(&c->rtmp);*ok=RTMP_SetupURL(&c->rtmp,c->filename.str);return true;
}
bool ff_vive_librtmp_enable_write(uint64_t ref){RTMP_EnableWrite(&((ViveLibRTMP *)(uintptr_t)ref)->ctx->rtmp);return true;}
bool ff_vive_librtmp_connect(uint64_t ref,uint64_t *ok){*ok=RTMP_Connect(&((ViveLibRTMP *)(uintptr_t)ref)->ctx->rtmp,NULL);return true;}
bool ff_vive_librtmp_connect_stream(uint64_t ref,uint64_t *ok){*ok=RTMP_ConnectStream(&((ViveLibRTMP *)(uintptr_t)ref)->ctx->rtmp,0);return true;}
bool ff_vive_librtmp_buffer(uint64_t ref,uint64_t *status)
{
#if CONFIG_NETWORK
    LibRTMPContext *c=((ViveLibRTMP *)(uintptr_t)ref)->ctx;int size=c->buffer_size;
    *status=setsockopt(c->rtmp.m_sb.sb_socket,SOL_SOCKET,SO_SNDBUF,&size,sizeof(size))?AVERROR_EXTERNAL:0;
#else
    *status=0;
#endif
    return true;
}
bool ff_vive_librtmp_ready(uint64_t ref){((ViveLibRTMP *)(uintptr_t)ref)->h->is_streamed=1;return true;}
bool ff_vive_librtmp_finish(uint64_t ref,uint64_t initialized)
{
    LibRTMPContext *ctx=((ViveLibRTMP *)(uintptr_t)ref)->ctx;
    if(initialized)RTMP_Close(&ctx->rtmp);av_bprint_finalize(&ctx->filename,NULL);return true;
}
static int rtmp_open(URLContext *s,const char *uri,int flags)
{
    LibRTMPContext *ctx=s->priv_data;
    const char *values[]={s->filename,ctx->app,ctx->tcurl,ctx->pageurl,ctx->swfurl,ctx->flashver,ctx->conn,ctx->playpath,ctx->subscribe,ctx->client_buffer_time,ctx->swfverify};
    ViveLibRTMP j={s,ctx,values};uint64_t fields=0,status,level;
    for(unsigned i=1;i<FF_ARRAY_ELEMS(values);i++)fields|=(uint64_t)(values[i]!=NULL)<<i;
    av_bprint_init(&ctx->filename,0,AV_BPRINT_SIZE_UNLIMITED);
    if(!vive_librtmp_log_level(av_log_get_level(),0,&level))return AVERROR_BUG;
    RTMP_LogSetLevel(level);RTMP_LogSetCallback(rtmp_log);
    return vive_librtmp_open((uintptr_t)&j,(uint8_t *)ctx->conn,ctx->conn?strlen(ctx->conn):0,fields,ctx->live,
                             flags&AVIO_FLAG_WRITE,CONFIG_NETWORK?ctx->buffer_size:-1,AVERROR(ENOMEM),AVERROR_UNKNOWN,
                             &status)?(int)status:AVERROR_BUG;
}
static int rtmp_close(URLContext *s)
{
    LibRTMPContext *ctx=s->priv_data;RTMP_Close(&ctx->rtmp);av_bprint_finalize(&ctx->filename,NULL);return 0;
}
static int rtmp_write(URLContext *s,const uint8_t *buf,int size)
{
    LibRTMPContext *ctx=s->priv_data;uint64_t status;
    return vive_librtmp_result(RTMP_Write(&ctx->rtmp,(const char *)buf,size),AVERROR_EOF,&status)?(int)status:AVERROR_BUG;
}
static int rtmp_read(URLContext *s,uint8_t *buf,int size)
{
    LibRTMPContext *ctx=s->priv_data;uint64_t status;
    return vive_librtmp_result(RTMP_Read(&ctx->rtmp,(char *)buf,size),AVERROR_EOF,&status)?(int)status:AVERROR_BUG;
}
bool ff_vive_librtmp_pause(uint64_t ref,uint64_t value,uint64_t *ok)
{
    *ok=RTMP_Pause(&((LibRTMPContext *)((URLContext *)(uintptr_t)ref)->priv_data)->rtmp,value);return true;
}
bool ff_vive_librtmp_seek(uint64_t ref,uint64_t timestamp,uint64_t *ok)
{
    *ok=RTMP_SendSeek(&((LibRTMPContext *)((URLContext *)(uintptr_t)ref)->priv_data)->rtmp,(int)timestamp);return true;
}
bool ff_vive_librtmp_time(uint64_t timestamp,uint64_t down,uint64_t *result)
{
    *result=av_rescale_rnd((int64_t)timestamp,1000,AV_TIME_BASE,down?AV_ROUND_DOWN:AV_ROUND_UP);return true;
}
static int rtmp_read_pause(void *opaque,int pause)
{
    uint64_t status;return vive_librtmp_pause((uintptr_t)opaque,pause,AVERROR_UNKNOWN,&status)?(int)status:AVERROR_BUG;
}
static int64_t rtmp_read_seek(void *opaque,int index,int64_t time,int flags)
{
    uint64_t status;return vive_librtmp_seek((uintptr_t)opaque,index,time,flags,AVERROR(ENOSYS),AVERROR_UNKNOWN,&status)?(int64_t)status:AVERROR_BUG;
}
