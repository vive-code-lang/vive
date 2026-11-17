/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "shorten_exports.h"
#include "libavutil/intreadwrite.h"

typedef struct {
    uint8_t *bitstream;
    unsigned allocated,physical;
    int maximum,available,index,bit,parsed,quit;
    int version,channels,typ,block,mean,wrap,shift,swap;
    int32_t *history[MAX_CHANNELS],*means[MAX_CHANNELS],*coeffs;
    uint8_t header[OUT_BUFFER_SIZE];
} ShortenContext;

typedef struct {
    AVCodecContext *ctx;
    ShortenContext *s;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
} SHNJob;

static size_t shn_history_bytes(const ShortenContext *s) {return (s->wrap+s->block)*sizeof(int32_t);}
static size_t shn_mean_bytes(const ShortenContext *s) {return FFMAX(1,s->mean)*sizeof(int32_t);}

bool ff_vive_shn_grow(uint64_t raw,uint64_t requested,uint64_t maximum,uint64_t *status)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    unsigned old=s->allocated;
    uint8_t *p=av_fast_realloc(s->bitstream,&s->allocated,requested+AV_INPUT_BUFFER_PADDING_SIZE);
    if(!p){av_log(j->ctx,AV_LOG_ERROR,"error allocating bitstream buffer\n");*status=AVERROR(ENOMEM);return true;}
    if(s->allocated>old)memset(p+old,0,s->allocated-old);
    s->bitstream=p;s->physical=s->allocated;s->maximum=maximum;*status=0;return true;
}
bool ff_vive_shn_append(uint64_t raw,uint64_t *retained,uint64_t *consumed,uint64_t *index)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    /* av_fast_realloc clears its size on refusal but leaves its original storage alive. */
    size_t cap=s->physical;
    if(!vive_shn_append(s->bitstream,cap,j->packet->data,j->packet->size,s->index,s->available,
                        s->maximum,s->allocated,AV_INPUT_BUFFER_PADDING_SIZE,index,retained,consumed))return false;
    s->index=*index;s->available=*retained;return true;
}

static int shn_diagnostic(AVCodecContext *ctx,unsigned why,uint64_t detail)
{
    int ret=AVERROR_INVALIDDATA;
    switch(why){
    case 0:return 0;
    case 1:av_log(ctx,AV_LOG_ERROR,"missing shorten magic 'ajkg'\n");break;
    case 2:av_log(ctx,AV_LOG_ERROR,"No channels reported\n");break;
    case 3:av_log(ctx,AV_LOG_ERROR,"too many channels: %d\n",(int)detail);break;
    case 4:av_log(ctx,AV_LOG_ERROR,"invalid or unsupported block size: %d\n",(int)detail);ret=AVERROR(EINVAL);break;
    case 5:av_log(ctx,AV_LOG_ERROR,"maxnlpc is: %d\n",(int)detail);break;
    case 6:av_log(ctx,AV_LOG_ERROR,"nmean is: %d\n",(int)detail);break;
    case 7:av_log(ctx,AV_LOG_ERROR,"invalid skip_bytes: %d\n",(int)detail);break;
    case 8:av_log(ctx,AV_LOG_ERROR,"missing verbatim section at beginning of stream\n");break;
    case 9:av_log(ctx,AV_LOG_ERROR,"header is wrong size: %d\n",(int)detail);break;
    case 10:avpriv_report_missing_feature(ctx,"unsupported bit packing %"PRIX32,av_bswap32((uint32_t)detail));ret=AVERROR_PATCHWELCOME;break;
    case 12:av_log(ctx,AV_LOG_ERROR,"missing AIFF tag\n");break;
    case 13:av_log(ctx,AV_LOG_ERROR,"no COMM chunk found\n");break;
    case 14:av_log(ctx,AV_LOG_ERROR,"COMM chunk was too short\n");break;
    case 15:av_log(ctx,AV_LOG_ERROR,"unsupported number of bits per sample: %d\n",(int)detail);ret=AVERROR(ENOSYS);break;
    case 16:av_log(ctx,AV_LOG_ERROR,"exp %d is out of range\n",(int)detail);break;
    case 18:av_log(ctx,AV_LOG_ERROR,"missing WAVE tag\n");break;
    case 19:av_log(ctx,AV_LOG_ERROR,"no fmt chunk found\n");break;
    case 20:av_log(ctx,AV_LOG_ERROR,"fmt chunk was too short\n");break;
    case 21:av_log(ctx,AV_LOG_ERROR,"unsupported wave format\n");ret=AVERROR(ENOSYS);break;
    case 23:av_log(ctx,AV_LOG_ERROR,"unknown shorten function %d\n",(int)detail);ret=0;break;
    case 24:avpriv_report_missing_feature(ctx,"Increasing block size");ret=AVERROR_PATCHWELCOME;break;
    case 25:av_log(ctx,AV_LOG_ERROR,"bitshift %d is invalid\n",(int)detail);break;
    case 26:av_log(ctx,AV_LOG_ERROR,"verbatim length %d invalid\n",(int)detail);break;
    case 27:av_log(ctx,AV_LOG_ERROR,"residual size unsupportd: %d\n",(int)detail);break;
    case 28:av_log(ctx,AV_LOG_ERROR,"invalid pred_order %d\n",(int)detail);ret=AVERROR(EINVAL);break;
    }
    return ret;
}
bool ff_vive_shn_header(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t *next,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    uint8_t layout[52];uint64_t why,detail;
    if(!vive_shn_header(s->bitstream+s->index,s->physical-s->index,s->header,sizeof(s->header),layout,sizeof(layout),
                        pos,limit,j->ctx->extradata_size>0,&why,&detail))return false;
    *next=AV_RL32(layout+48);
    if(why!=1){
        s->version=AV_RL32(layout);s->typ=AV_RL32(layout+4);s->channels=AV_RL32(layout+8);
        s->block=AV_RL32(layout+12);s->mean=(int32_t)AV_RL32(layout+16);s->wrap=AV_RL32(layout+20);
        if(AV_RL32(layout+40) && j->ctx->ch_layout.nb_channels!=s->channels){
            av_channel_layout_uninit(&j->ctx->ch_layout);j->ctx->ch_layout.nb_channels=s->channels;
            j->ctx->ch_layout.order=AV_CHANNEL_ORDER_UNSPEC;
        }
        const uint32_t fields=AV_RL32(layout+44);
        if(fields & 1){
            j->ctx->bits_per_coded_sample=AV_RL32(layout+28);
            s->swap=AV_RL32(layout+32);
        }
        if(fields & 2)j->ctx->sample_rate=(int32_t)AV_RL32(layout+24);
        if(fields && !why && detail)av_log(j->ctx,AV_LOG_INFO,"%d header bytes unparsed\n",(int)detail);
    }
    *code=shn_diagnostic(j->ctx,why,detail);return true;
}
bool ff_vive_shn_layout(uint64_t raw,uint64_t *channels,uint64_t *block,uint64_t *typ)
{
    SHNJob *j=(void *)(uintptr_t)raw;*channels=j->s->channels;*block=j->s->block;*typ=j->s->typ;return true;
}
bool ff_vive_shn_alloc_means(uint64_t raw,uint64_t ch,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    *code=av_reallocp_array(&s->means[ch],sizeof(int32_t),FFMAX(1,s->mean));return true;
}
bool ff_vive_shn_alloc_history(uint64_t raw,uint64_t ch,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    *code=av_reallocp_array(&s->history[ch],s->block+s->wrap,sizeof(int32_t));return true;
}
bool ff_vive_shn_alloc_lpc(uint64_t raw,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    *code=av_reallocp_array(&s->coeffs,s->wrap,sizeof(*s->coeffs));return true;
}
bool ff_vive_shn_init_channel(uint64_t raw,uint64_t c)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;
    return vive_shn_init_history((uint8_t *)s->history[c],shn_history_bytes(s),(uint8_t *)s->means[c],shn_mean_bytes(s),
                                 s->wrap,(uint32_t)s->mean,s->typ);
}
bool ff_vive_shn_ready(uint64_t raw,uint64_t typ)
{
    SHNJob *j=(void *)(uintptr_t)raw;j->s->shift=0;j->s->parsed=1;
    j->ctx->sample_fmt=typ==TYPE_U8?AV_SAMPLE_FMT_U8P:AV_SAMPLE_FMT_S16P;return true;
}
bool ff_vive_shn_unknown_type(uint64_t raw)
{
    SHNJob *j=(void *)(uintptr_t)raw;av_log(j->ctx,AV_LOG_ERROR,"unknown audio type\n");return true;
}
bool ff_vive_shn_control(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t *next,uint64_t *action,uint64_t *tag,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;uint64_t block,shift,why,detail;
    if(!vive_shn_command(s->bitstream+s->index,s->physical-s->index,pos,limit,s->version,s->block,s->shift,
                         next,&block,&shift,action,tag,&why,&detail))return false;
    s->block=block;s->shift=shift;if(*action==3)s->quit=1;
    *code=shn_diagnostic(j->ctx,why,detail);return true;
}
bool ff_vive_shn_audio(uint64_t raw,uint64_t ch,uint64_t cmd,uint64_t pos,uint64_t limit,uint64_t *next,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;size_t history=shn_history_bytes(s),means=shn_mean_bytes(s);
    uint64_t why,detail;size_t coeff=s->wrap*sizeof(*s->coeffs);
    if(!vive_shn_channel(s->bitstream+s->index,s->physical-s->index,(uint8_t *)s->history[ch],history,
                         (uint8_t *)s->means[ch],means,(uint8_t *)s->coeffs,coeff,pos,limit,cmd,s->version,
                         s->block,s->wrap,(uint32_t)s->mean,s->shift,next,&why,&detail))return false;
    *code=shn_diagnostic(j->ctx,why?why+26:0,detail);return true;
}
bool ff_vive_shn_frame(uint64_t raw,uint64_t *code)
{
    SHNJob *j=(void *)(uintptr_t)raw;j->frame->nb_samples=j->s->block;*code=ff_get_buffer(j->ctx,j->frame,0);return true;
}
bool ff_vive_shn_plane(uint64_t raw,uint64_t ch)
{
    SHNJob *j=(void *)(uintptr_t)raw;ShortenContext *s=j->s;uint8_t *p=j->frame->extended_data[ch];
    AVBufferRef *b=av_frame_get_plane_buffer(j->frame,ch);
    if(!p || !b)return false;
    uintptr_t offset=(uintptr_t)p-(uintptr_t)b->data;
    if(offset>b->size)return false;
    size_t cap=FFMIN(b->size-offset,(size_t)j->frame->linesize[0]);
    return vive_shn_plane((uint8_t *)s->history[ch],shn_history_bytes(s),p,cap,s->wrap,s->block,s->typ,s->swap,HAVE_BIGENDIAN);
}
bool ff_vive_shn_drop_frame(uint64_t raw)
{
    SHNJob *j=(void *)(uintptr_t)raw;av_frame_unref(j->frame);*j->got=0;return true;
}
bool ff_vive_shn_got(uint64_t raw,uint64_t value)
{
    SHNJob *j=(void *)(uintptr_t)raw;*j->got=value;return true;
}
bool ff_vive_shn_consume(uint64_t raw,uint64_t index,uint64_t remaining,uint64_t bit,uint64_t over)
{
    SHNJob *j=(void *)(uintptr_t)raw;j->s->index=index;j->s->available=remaining;j->s->bit=bit;
    if(over)av_log(j->ctx,AV_LOG_ERROR,"overread: %d\n",(int)over);
    return true;
}
bool ff_vive_shn_channel_free(uint64_t raw,uint64_t ch)
{
    SHNJob *j=(void *)(uintptr_t)raw;av_freep(&j->s->history[ch]);av_freep(&j->s->means[ch]);return true;
}
bool ff_vive_shn_stream_free(uint64_t raw)
{
    SHNJob *j=(void *)(uintptr_t)raw;av_freep(&j->s->bitstream);return true;
}
bool ff_vive_shn_lpc_free(uint64_t raw)
{
    SHNJob *j=(void *)(uintptr_t)raw;av_freep(&j->s->coeffs);return true;
}
static av_cold int shorten_decode_init(AVCodecContext *avctx){return 0;}
static int shorten_decode_frame(AVCodecContext *ctx,AVFrame *frame,int *got,AVPacket *packet)
{
    ShortenContext *s=ctx->priv_data;SHNJob job={ctx,s,frame,packet,got};uint64_t rc;
    return vive_shn_receive((uintptr_t)&job,packet->size,!!packet->data,s->maximum,s->parsed,s->quit,s->bit,
                            AVERROR_PATCHWELCOME,AVERROR_INVALIDDATA,AVERROR_EXTERNAL,&rc)?(int)(int64_t)rc:AVERROR_EXTERNAL;
}
static av_cold int shorten_decode_close(AVCodecContext *ctx)
{
    ShortenContext *s=ctx->priv_data;SHNJob job={.ctx=ctx,.s=s};uint64_t rc;
    return vive_shn_close((uintptr_t)&job,s->channels,&rc)?(int)(int64_t)rc:AVERROR_EXTERNAL;
}
