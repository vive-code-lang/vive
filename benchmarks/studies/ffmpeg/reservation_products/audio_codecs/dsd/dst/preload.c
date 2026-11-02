#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/channel_layout.h"
#include "libavutil/frame.h"

static unsigned char byte;
static int get_frame(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int ret=avcodec_default_get_buffer2(ctx,frame,flags);
    if(ret>=0)memset(frame->data[0],byte,(size_t)frame->nb_samples*2*sizeof(float));
    return ret;
}
int main(int argc,char **argv)
{
    if(argc!=3)return 2;
    byte=(unsigned char)atoi(argv[1]);FILE *source=fopen(argv[2],"rb");
    const AVCodec *codec=avcodec_find_decoder_by_name("dst");AVCodecContext *ctx=avcodec_alloc_context3(codec);AVPacket *packet=av_packet_alloc();AVFrame *frame=av_frame_alloc();
    ctx->sample_rate=352800;ctx->thread_count=1;av_channel_layout_default(&ctx->ch_layout,2);ctx->get_buffer2=get_frame;
    if(!source || avcodec_open2(ctx,codec,NULL)<0 || av_new_packet(packet,9409)<0)return 3;
    packet->data[0]=0;if(fread(packet->data+1,1,9408,source)!=9408)return 4;fclose(source);
    if(avcodec_send_packet(ctx,packet)<0 || avcodec_receive_frame(ctx,frame)<0 || frame->nb_samples!=4704)return 5;
    if(fwrite(frame->data[0],2*sizeof(float),frame->nb_samples,stdout)!=(size_t)frame->nb_samples)return 6;
    av_frame_free(&frame);av_packet_free(&packet);avcodec_free_context(&ctx);return 0;
}
