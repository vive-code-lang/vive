/* Time the live registered decoder with genuinely demuxed packets already resident. */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <time.h>
#include <libavformat/avformat.h>
#include <libavcodec/avcodec.h>
static uint64_t clock_ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return t.tv_sec*UINT64_C(1000000000)+t.tv_nsec;}
int main(int argc,char **argv){
    if(argc!=3)return 2;int n=atoi(argv[1]);AVFormatContext *f=NULL;
    if(avformat_open_input(&f,argv[2],NULL,NULL)<0||avformat_find_stream_info(f,NULL)<0)return 3;
    int v=av_find_best_stream(f,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);if(v<0)return 4;
    AVPacket *packets[12]={0},*p=av_packet_alloc();int size=0;
    while(size<12 && av_read_frame(f,p)>=0){if(p->stream_index==v)packets[size++]=av_packet_clone(p);av_packet_unref(p);}
    AVCodecContext *ctx=avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_PRORES));avcodec_parameters_to_context(ctx,f->streams[v]->codecpar);ctx->thread_count=1;
    if(!size||avcodec_open2(ctx,NULL,NULL)<0)return 5;AVFrame *pic=av_frame_alloc();uint64_t start=0,check=0,frames=0,pixels=0;
    for(int i=-1;i<n;i++){
        if(i==0)start=clock_ns();
        for(int j=0;j<size;j++){
            if(avcodec_send_packet(ctx,packets[j])<0)return 6;
            int rc;while((rc=avcodec_receive_frame(ctx,pic))>=0){
                if(pic->decode_error_flags)return 8;
                if(i>=0){frames++;pixels+=(uint64_t)pic->width*pic->height;
                    int plane=pic->data[3]?3:0;check+=pic->data[plane][0]+pic->data[plane][(pic->height-1)*(ptrdiff_t)pic->linesize[plane]+2*(pic->width-1)];}
                av_frame_unref(pic);
            }
            if(rc!=AVERROR(EAGAIN))return 7;
        }
    }
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",clock_ns()-start,frames,pixels,check);
    av_frame_free(&pic);avcodec_free_context(&ctx);for(int i=0;i<size;i++)av_packet_free(&packets[i]);av_packet_free(&p);avformat_close_input(&f);return 0;
}
