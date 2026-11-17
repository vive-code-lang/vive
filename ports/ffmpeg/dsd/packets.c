/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

static int refuse;
static int allocate(AVCodecContext *av, AVFrame *frame, int flags)
{
    if (refuse) {refuse=0;return AVERROR(ENOMEM);}
    return avcodec_default_get_buffer2(av,frame,flags);
}

int main(int argc,char **argv)
{
    if(argc!=2) return 2;
    FILE *pcm=fopen(argv[1],"wb");
    if(!pcm)return 3;
    const char *names[]={"dsd_lsbf","dsd_msbf","dsd_lsbf_planar","dsd_msbf_planar"};
    unsigned calls=0,frames=0;
    AVFrame *f=av_frame_alloc();
    for(unsigned kind=0;kind<4;kind++)for(int channels=1;channels<=6;channels++)for(int threads=1;threads<=4;threads+=3){
        const AVCodec *dec=avcodec_find_decoder_by_name(names[kind]);
        AVCodecContext *av=avcodec_alloc_context3(dec);
        if(!dec || !av)return 4;
        av->sample_rate=352800;av->ch_layout.nb_channels=channels;av->ch_layout.order=AV_CHANNEL_ORDER_UNSPEC;
        av->thread_count=threads;av->get_buffer2=allocate;
        if(avcodec_open2(av,dec,NULL)<0)return 5;
        for(unsigned step=0;step<9;step++){
            if(step==4)avcodec_flush_buffers(av);
            refuse=step==6;
            int samples=(int[]){1,2,7,17,63,88,11,191,256}[step];
            AVPacket *p=av_packet_alloc();int n=channels*samples+(int)step%channels;
            if(!p || av_new_packet(p,n)<0)return 6;
            for(int j=0;j<n;j++)p->data[j]=(j*173+step*29+channels*3+kind*7)&255;
            p->pts=1000+step;
            int ret=avcodec_send_packet(av,p);av_packet_free(&p);calls++;
            printf("%u %d %d %u %d",kind,channels,threads,step,ret);
            while((ret=avcodec_receive_frame(av,f))==0){
                printf(" f%d:%d:%"PRId64,f->nb_samples,f->format,f->pts);
                for(int c=0;c<channels;c++)
                    if(fwrite(f->extended_data[c],4,f->nb_samples,pcm)!=(size_t)f->nb_samples)return 7;
                av_frame_unref(f);frames++;
            }
            printf(" r%d\n",ret);
        }
        avcodec_free_context(&av);
    }
    av_frame_free(&f);
    fprintf(stderr,"%u public DSD packet calls, %u frames\n",calls,frames);
    return fclose(pcm);
}
