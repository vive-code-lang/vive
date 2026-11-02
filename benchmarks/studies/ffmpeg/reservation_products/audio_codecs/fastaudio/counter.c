/* Count the real registered decoder, its frame allocation and timestamping.
 * Packet creation, PCM output and teardown are outside the collected region. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavutil/intreadwrite.h"
int main(int argc,char **argv)
{
    if(argc!=3)return 2;
    size_t limit=strtoul(argv[1],NULL,10),frames=0,samples=0;
    FILE *stream=fopen(argv[2],"rb");
    const AVCodec *decoder=avcodec_find_decoder_by_name("fastaudio");
    AVCodecContext *ctx=avcodec_alloc_context3(decoder);AVFrame *frame=av_frame_alloc();AVPacket *packet=av_packet_alloc();
    if(!stream||!ctx||!frame||!packet)return 2;
    av_channel_layout_default(&ctx->ch_layout,2);ctx->sample_rate=44100;ctx->thread_count=1;
    if(avcodec_open2(ctx,decoder,NULL)<0)return 2;
    for(size_t i=0;i<limit;i++){
        uint8_t header[4];if(fread(header,1,4,stream)!=4)return 3;
        uint32_t n=AV_RB32(header);if(av_new_packet(packet,n)<0||fread(packet->data,1,n,stream)!=n)return 3;
        CALLGRIND_TOGGLE_COLLECT;
        int send=avcodec_send_packet(ctx,packet);
        int got=avcodec_receive_frame(ctx,frame);
        CALLGRIND_TOGGLE_COLLECT;
        if(send<0||got<0||frame->format!=AV_SAMPLE_FMT_FLTP)return 4;
        ++frames;samples+=frame->nb_samples;
        for(int s=0;s<frame->nb_samples;s++)
            for(int ch=0;ch<2;ch++)
                if(fwrite(frame->extended_data[ch]+4*s,4,1,stdout)!=1)return 5;
        av_frame_unref(frame);av_packet_unref(packet);
    }
    av_packet_free(&packet);av_frame_free(&frame);avcodec_free_context(&ctx);fclose(stream);
    fprintf(stderr,"%zu registered packets %zu stereo samples\n",frames,samples);return 0;
}
