/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    av_log_set_level(AV_LOG_QUIET);
    AVFormatContext *fmt = NULL;
    if (avformat_open_input(&fmt,argv[1],NULL,NULL)<0 || avformat_find_stream_info(fmt,NULL)<0) return 3;
    AVPacket *packet = av_packet_alloc();
    while (av_read_frame(fmt,packet)>=0 && packet->stream_index!=0) av_packet_unref(packet);
    if (!packet->size) return 4;
    FILE *pcm = fopen(argv[2],"wb");
    FILE *trace = fopen(argv[3],"w");
    if (!pcm || !trace) return 5;
    const AVCodec *dec = avcodec_find_decoder(AV_CODEC_ID_RKA);
    AVFrame *f = av_frame_alloc();
    unsigned cases = 0, frames = 0;
    for (unsigned channels=1;channels<=2;channels++)
      for (unsigned depth=8;depth<=16;depth+=8)
       for (unsigned corr=0;corr<channels;corr++)
        for (unsigned mode=0;mode<4;mode++) {
            AVCodecContext *c = avcodec_alloc_context3(dec);
            if (!c || avcodec_parameters_to_context(c,fmt->streams[0]->codecpar)<0) return 6;
            c->extradata[12]=channels; c->extradata[13]=depth;
            c->extradata[14] = mode==0 ? 0 : mode==1 ? 2 : mode==2 ? 1 : 8;
            c->extradata[15]=2|corr|(mode>=2 ? 4 : 0);
            int ret=avcodec_open2(c,dec,NULL);
            fprintf(trace,"%u %u %u %u init=%d",channels,depth,corr,mode,ret);
            if(ret<0)return 7;
            for (unsigned n=0;n<5;n++) {
                AVPacket *p=av_packet_clone(packet);
                if (!p)return 8;
                if(n==0)p->size=4;
                if(n==1)p->size=19;
                if(n==2)p->size=512;
                if(n==3)avcodec_flush_buffers(c);
                ret=avcodec_send_packet(c,p);av_packet_free(&p);
                fprintf(trace," send=%d",ret);
                while ((ret=avcodec_receive_frame(c,f))==0) {
                    int bytes=f->nb_samples*(depth/8);
                    fprintf(trace," frame=%d,%d,%d",f->nb_samples,f->format,f->ch_layout.nb_channels);
                    for(unsigned ch=0;ch<channels;ch++)
                        if(fwrite(f->extended_data[ch],1,bytes,pcm)!=(size_t)bytes)return 9;
                    av_frame_unref(f);frames++;
                }
                fprintf(trace," receive=%d",ret);cases++;
            }
            fputc('\n',trace);avcodec_free_context(&c);
        }
    av_frame_free(&f);av_packet_free(&packet);avformat_close_input(&fmt);
    printf("%u continued AVCodec packet submissions, %u returned frames\n",cases,frames);
    return fclose(trace)||fclose(pcm);
}
