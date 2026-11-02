/* Time complete AVCodec decoding of already-demuxed packets. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
static uint64_t nsec(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
int main(int argc,char **argv) {
    if(argc<3)return 1;
    AVFormatContext *s=NULL;const int cycles=atoi(argv[1]);
    if(avformat_open_input(&s,argv[2],NULL,NULL)<0||avformat_find_stream_info(s,NULL)<0)return 2;
    const AVCodec *d=avcodec_find_decoder(AV_CODEC_ID_QOA);AVCodecContext *ctx=avcodec_alloc_context3(d);
    if(avcodec_parameters_to_context(ctx,s->streams[0]->codecpar)<0||avcodec_open2(ctx,d,NULL)<0)return 3;
    AVPacket **list=NULL;size_t count=0;AVPacket *p=av_packet_alloc();AVFrame *f=av_frame_alloc();
    while(av_read_frame(s,p)>=0) {list=realloc(list,(count+1)*sizeof(*list));list[count++]=av_packet_clone(p);av_packet_unref(p);}
    uint64_t samples=0,sum=0,start=0;
    for(int rep=-1;rep<cycles;rep++){
        if(!rep){samples=0;sum=0;start=nsec();}
        for(size_t i=0;i<count;i++){
            if(avcodec_send_packet(ctx,list[i])<0||avcodec_receive_frame(ctx,f)<0)return 4;
            samples+=(uint64_t)f->nb_samples*f->ch_layout.nb_channels;
            sum+=(uint16_t)((int16_t*)f->data[0])[f->nb_samples*f->ch_layout.nb_channels-1];
            av_frame_unref(f);
        }
    }
    uint64_t elapsed=nsec()-start;
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",elapsed,samples,(uint64_t)cycles*count,sum);
    for(size_t i=0;i<count;i++)av_packet_free(&list[i]);free(list);av_packet_free(&p);av_frame_free(&f);avcodec_free_context(&ctx);avformat_close_input(&s);
    return 0;
}
