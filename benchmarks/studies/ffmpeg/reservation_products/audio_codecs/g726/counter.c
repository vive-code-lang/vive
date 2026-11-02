/* Measure the public registered codec. Allocate and inspect buffers outside the interval. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"

int main(int argc,char **argv)
{
    if(argc!=5) return 1;
    int encode=!strcmp(argv[1],"encode"),width=atoi(argv[3]);
    const AVCodec *codec=encode?avcodec_find_encoder_by_name(argv[2]):avcodec_find_decoder_by_name(argv[2]);
    AVCodecContext *ctx=avcodec_alloc_context3(codec);AVFrame *frame=av_frame_alloc();AVPacket *pkt=av_packet_alloc();FILE *file=fopen(argv[4],"rb");
    if(!codec||!ctx||!frame||!pkt||!file) return 1;
    av_channel_layout_default(&ctx->ch_layout,1);ctx->sample_rate=8000;ctx->time_base=(AVRational){1,8000};
    ctx->sample_fmt=AV_SAMPLE_FMT_S16;ctx->bits_per_coded_sample=width;ctx->bit_rate=width*8000;ctx->thread_count=1;
    av_log_set_level(AV_LOG_QUIET);
    if(avcodec_open2(ctx,codec,NULL)<0) return 2;
    unsigned records=0;uint8_t hdr[4];
    while(fread(hdr,1,4,file)==4) {
        unsigned bytes=AV_RB32(hdr);int submit,receive;
        if(encode){
            frame->nb_samples=bytes/2;frame->format=ctx->sample_fmt;frame->sample_rate=8000;
            if(av_channel_layout_copy(&frame->ch_layout,&ctx->ch_layout)<0||av_frame_get_buffer(frame,0)<0||fread(frame->data[0],1,bytes,file)!=bytes) return 3;
            CALLGRIND_TOGGLE_COLLECT;
            submit=avcodec_send_frame(ctx,frame);receive=avcodec_receive_packet(ctx,pkt);
            CALLGRIND_TOGGLE_COLLECT;
            if(submit<0||receive<0||fwrite(pkt->data,1,pkt->size,stdout)!=(size_t)pkt->size) return 4;
        }else{
            if(av_new_packet(pkt,bytes)<0||fread(pkt->data,1,bytes,file)!=bytes) return 3;
            CALLGRIND_TOGGLE_COLLECT;
            submit=avcodec_send_packet(ctx,pkt);receive=avcodec_receive_frame(ctx,frame);
            CALLGRIND_TOGGLE_COLLECT;
            if(submit<0||receive<0||fwrite(frame->data[0],2,frame->nb_samples,stdout)!=(size_t)frame->nb_samples) return 4;
        }
        av_packet_unref(pkt);av_frame_unref(frame);records++;
    }
    fclose(file);av_frame_free(&frame);av_packet_free(&pkt);avcodec_free_context(&ctx);
    return records==0;
}
