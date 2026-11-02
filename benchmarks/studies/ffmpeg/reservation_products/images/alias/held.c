/* Use a real AVCodecContext and carry packet/frame owners through subsequent sends. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/pixfmt.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/log.h"

static int released, allocations, failures, encfail;
static const char *grant;
void __real_av_fast_padded_malloc(void *, unsigned *, size_t);
void __wrap_av_fast_padded_malloc(void *p, unsigned *size, size_t min)
{
    if (encfail) { av_freep(p); *size = 0; failures++; }
    else __real_av_fast_padded_malloc(p,size,min);
}
static void drop(void *opaque,uint8_t *data) { released++; av_free(data); }
static int custom(AVCodecContext *s,AVFrame *f,int flags)
{
    allocations++;
    if (!strcmp(grant,"denied")) { failures++; return AVERROR(ENOMEM); }
    int step=s->pix_fmt==AV_PIX_FMT_BGR24?3:1;
    size_t row=(size_t)f->width*step, pitch=row+7, size=pitch*(f->height-1)+row;
    uint8_t *p=av_mallocz(size+64);
    if(!p) return AVERROR(ENOMEM);
    f->buf[0]=av_buffer_create(p,size,drop,NULL,!strcmp(grant,"readonly")?AV_BUFFER_FLAG_READONLY:0);
    f->data[0]=p;
    f->linesize[0]=pitch;
    if(!strcmp(grant,"negative")) {f->data[0]=p+(f->height-1)*pitch;f->linesize[0]=-(int)pitch;}
    if(!strcmp(grant,"covered") || !strcmp(grant,"short")){
        if(!strcmp(grant,"covered"))f->buf[1]=av_buffer_ref(f->buf[0]);
        f->buf[0]->size--;
    }
    return 0;
}
static AVPacket *read_packet(const char *path)
{
    FILE *f=fopen(path,"rb");if(!f)return NULL;
    fseek(f,0,SEEK_END);long n=ftell(f);rewind(f);
    AVPacket *p=av_packet_alloc();
    if(!p || av_new_packet(p,n)<0 || fread(p->data,1,n,f)!=(size_t)n)exit(2);
    fclose(f);return p;
}
static void dump(FILE *f,const AVFrame *p)
{
    int step=p->format==AV_PIX_FMT_BGR24?3:1;
    for(int y=0;y<p->height;y++)fwrite(p->data[0]+(ptrdiff_t)y*p->linesize[0],1,p->width*step,f);
}
static int decode(const char *path,const char *output,int repeat)
{
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_ALIAS_PIX);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);ctx->thread_count=1;ctx->get_buffer2=custom;
    if(avcodec_open2(ctx,codec,NULL)<0)return 2;
    AVPacket *packet=read_packet(path);AVFrame *frame=av_frame_alloc(), *retained=NULL;
    int send=0,receive=0,original=packet->size;
    FILE *out=fopen(output,"wb"); if(!out)return 2;
    for(int i=0;i<repeat;i++){
        send=avcodec_send_packet(ctx,packet);
        receive=send<0?send:avcodec_receive_frame(ctx,frame);
        if(receive<0) break;
        if(!retained)retained=av_frame_clone(frame);
        av_frame_unref(frame);
    }
    av_packet_free(&packet);
    av_frame_free(&frame);avcodec_free_context(&ctx);
    int held=released;
    if(retained)dump(out,retained);
    av_frame_free(&retained);fclose(out);
    printf("send=%d receive=%d size=%d alloc=%d failed=%d before=%d after=%d\n",send,receive,original,allocations,failures,held,released);
    return 0;
}
static int recover(const char *good,const char *bad,const char *output)
{
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_ALIAS_PIX);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);ctx->thread_count=1;ctx->get_buffer2=custom;
    if(avcodec_open2(ctx,codec,NULL)<0)return 2;
    AVPacket *g=read_packet(good), *b=read_packet(bad);
    AVFrame *frame=av_frame_alloc(), *hold=NULL;
    int code[3];
    FILE *f=fopen(output,"wb");if(!f)return 2;
    for(int i=0;i<3;i++){
        int ret=avcodec_send_packet(ctx,i==1?b:g);
        code[i]=ret<0?ret:avcodec_receive_frame(ctx,frame);
        if(code[i]==0){
            if(i==0)hold=av_frame_clone(frame);
            if(i==2)dump(f,frame);
            av_frame_unref(frame);
        }
    }
    av_packet_free(&g);av_packet_free(&b);av_frame_free(&frame);avcodec_free_context(&ctx);
    int before=released;if(hold)dump(f,hold);av_frame_free(&hold);fclose(f);
    printf("first=%d middle=%d final=%d alloc=%d before=%d after=%d\n",code[0],code[1],code[2],allocations,before,released);
    return 0;
}

static int encode(const char *path,const char *output,int width,int height,int step,int repeat)
{
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_ALIAS_PIX);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);
    ctx->width=width;ctx->height=height;ctx->pix_fmt=step==3?AV_PIX_FMT_BGR24:AV_PIX_FMT_GRAY8;
    ctx->time_base=(AVRational){1,25};ctx->thread_count=1;
    if(avcodec_open2(ctx,codec,NULL)<0)return 2;
    AVFrame *input=av_frame_alloc();
    input->format=ctx->pix_fmt;input->width=width;input->height=height;
    int st=custom(ctx,input,0);
    if(st<0)return 2;
    FILE *f=fopen(path,"rb");if(!f)return 2;
    for(int y=0;y<height;y++)if(fread(input->data[0]+(ptrdiff_t)y*input->linesize[0],1,width*step,f)!=(size_t)width*step)return 2;
    fclose(f);
    AVPacket *pkt=av_packet_alloc(), *retained=NULL;int send=0,receive=0;
    for(int i=0;i<repeat;i++){
        input->pts=i;encfail=!strcmp(grant,"allocfail");
        send=avcodec_send_frame(ctx,input);
        receive=send<0?send:avcodec_receive_packet(ctx,pkt);
        encfail=0;
        if(receive<0)break;
        if(!retained)retained=av_packet_clone(pkt);
        av_packet_unref(pkt);
    }
    av_frame_free(&input);av_packet_free(&pkt);avcodec_free_context(&ctx);
    FILE *out=fopen(output,"wb");if(!out)return 2;
    int size=retained?retained->size:0;
    if(retained)fwrite(retained->data,1,size,out);
    fclose(out);av_packet_free(&retained);
    printf("send=%d receive=%d size=%d alloc=%d failed=%d after=%d\n",send,receive,size,allocations,failures,released);
    return 0;
}
int main(int argc,char **argv)
{
    if(argc<6)return 2;
    av_log_set_level(AV_LOG_ERROR);grant=argv[4];
    if(!strcmp(argv[1],"recover")){grant="negative";return recover(argv[2],argv[3],argv[4]);}
    if(!strcmp(argv[1],"dec"))return decode(argv[2],argv[3],atoi(argv[5]));
    if(argc!=9)return 2;
    return encode(argv[2],argv[3],atoi(argv[6]),atoi(argv[7]),atoi(argv[8]),atoi(argv[5]));
}
