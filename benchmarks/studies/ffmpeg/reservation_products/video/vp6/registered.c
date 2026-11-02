#include <inttypes.h>
#include <unistd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"

static void write32(FILE *f, uint32_t v)
{
    uint8_t a[4] = {v, v>>8, v>>16, v>>24};
    if (fwrite(a,1,4,f)!=4) exit(3);
}
static int read32(FILE *f, uint32_t *out)
{
    uint8_t a[4]; size_t n=fread(a,1,4,f);
    if (!n) return 0;
    if (n!=4) exit(4);
    *out=a[0]|(uint32_t)a[1]<<8|(uint32_t)a[2]<<16|(uint32_t)a[3]<<24;
    return 1;
}

static int dump(const char *path,const char *out)
{
    AVFormatContext *fmt=NULL; AVPacket *p=av_packet_alloc(); FILE *f=fopen(out,"wb");
    int ret=avformat_open_input(&fmt,path,NULL,NULL),i=-1,packets=0;int64_t bytes=0;
    if(!f||!p||ret<0) return 2;
    /* FLV creates its stream when it consumes its first media tag. */
    if (!fmt->nb_streams) avformat_find_stream_info(fmt,NULL);
    for (unsigned j=0;j<fmt->nb_streams;j++)
        if (fmt->streams[j]->codecpar->codec_type==AVMEDIA_TYPE_VIDEO) {i=j;break;}
    if(i<0)return 3;
    AVCodecParameters *par=fmt->streams[i]->codecpar;
    write32(f,par->codec_id);write32(f,par->width);write32(f,par->height);write32(f,par->extradata_size);
    if(par->extradata_size)fwrite(par->extradata,1,par->extradata_size,f);
    while((ret=av_read_frame(fmt,p))>=0){
        if(p->stream_index==i){write32(f,p->size);write32(f,p->flags);fwrite(p->data,1,p->size,f);packets++;bytes+=p->size;}
        av_packet_unref(p);
    }
    fprintf(stderr,"dump codec=%s geometry=%dx%d extra=%d packets=%d bytes=%"PRId64" terminal=%d\n",
            avcodec_get_name(par->codec_id),par->width,par->height,par->extradata_size,packets,bytes,ret);
    fclose(f);av_packet_free(&p);avformat_close_input(&fmt);return 0;
}
static int picture(const AVFrame *f, uint8_t **bytes)
{
    int size=av_image_get_buffer_size(f->format,f->width,f->height,1);
    if(size<0)return size;
    *bytes=av_malloc(size);
    if(!*bytes)return AVERROR(ENOMEM);
    return av_image_copy_to_buffer(*bytes,size,(const uint8_t *const *)f->data,
                                   f->linesize,f->format,f->width,f->height,1);
}
static int emit(AVCodecContext *dec,AVFrame *f,AVFrame *held,uint8_t **first,int *held_size,int *frames)
{
    int ret;
    while((ret=avcodec_receive_frame(dec,f))>=0){
        uint8_t *bytes=NULL;int n=picture(f,&bytes);
        if(n<0)return n;
        fprintf(stderr,"FRAME i=%d size=%d shape=%d,%d format=%d key=%d\n",*frames,n,f->width,
                f->height,f->format,!!(f->flags&AV_FRAME_FLAG_KEY));
        if(*frames==0) {ret=av_frame_ref(held,f);if(ret<0)return ret;*first=av_memdup(bytes,n);*held_size=n;}
        if(fwrite(bytes,1,n,stdout)!=(size_t)n)return AVERROR(EIO);
        (*frames)++;av_free(bytes);av_frame_unref(f);
    }
    return ret;
}
static int get_frame(AVCodecContext *s,AVFrame *frame,int flags)
{
    static int calls;
    const char *which=getenv("VP6_DENY_FRAME");
    if(++calls && which && calls==atoi(which)){
        fprintf(stderr,"FAULT frame call=%d\n",calls);
        return AVERROR(ENOMEM);
    }
    return avcodec_default_get_buffer2(s,frame,flags);
}
static int decode(int argc,char **argv)
{
    if(argc!=7)return 2;
    FILE *in=fopen(argv[2],"rb");AVPacket *pkt=av_packet_alloc(),*kept=av_packet_alloc();
    AVFrame *frame=av_frame_alloc(),*held=av_frame_alloc();
    uint8_t *picture0=NULL,*packet0=NULL;int pic_size=0,frames=0,packets=0,errors=0,status;
    uint32_t codec,w,h,n,flags;
    if(!in||!pkt||!kept||!frame||!held||!read32(in,&codec)||!read32(in,&w)||!read32(in,&h)||!read32(in,&n))return 3;
    const AVCodec *decoder=avcodec_find_decoder((enum AVCodecID)codec);if(!decoder)return 4;
    AVCodecContext *s=avcodec_alloc_context3(decoder);if(!s)return 5;
    s->width=w;s->height=h;s->get_buffer2=get_frame;s->thread_count=1;s->flags|=AV_CODEC_FLAG_BITEXACT;s->skip_alpha=atoi(argv[3]);
    if(atoll(argv[4]))s->max_pixels=atoll(argv[4]);
    if(n){s->extradata=av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);if(!s->extradata||fread(s->extradata,1,n,in)!=n)return 6;s->extradata_size=n;}
    status=avcodec_open2(s,decoder,NULL);fprintf(stderr,"OPEN %s rc=%d size=%dx%d extra=%u\n",decoder->name,status,s->width,s->height,n);
    int limit=atoi(argv[5]),flush_at=atoi(argv[6]);
    if(status>=0)while(packets<limit&&read32(in,&n)&&read32(in,&flags)){
        if(av_new_packet(pkt,n)<0||(n&&fread(pkt->data,1,n,in)!=n))return 7;
        pkt->flags=flags;pkt->pts=packets;pkt->dts=packets;
        if(!kept->buf && n){if(av_packet_ref(kept,pkt)<0)return 8;packet0=av_memdup(pkt->data,n);}
        if(packets==flush_at)avcodec_flush_buffers(s);
        status=avcodec_send_packet(s,pkt);int ret=emit(s,frame,held,&picture0,&pic_size,&frames);
        fprintf(stderr,"SEND i=%d size=%u rc=%d drain=%d coded=%dx%d shown=%dx%d\n",
                packets,n,status,ret,s->coded_width,s->coded_height,s->width,s->height);
        if(status<0)errors++;av_packet_unref(pkt);packets++;
    }
    if(status>=0){status=avcodec_send_packet(s,NULL);emit(s,frame,held,&picture0,&pic_size,&frames);}
    fclose(in);avcodec_free_context(&s);av_frame_free(&frame);av_packet_free(&pkt);
    uint8_t *after=NULL;int changed=0;
    if(held->buf[0]){
        int n=picture(held,&after);changed=n!=pic_size || memcmp(picture0,after,n)!=0;av_free(after);
    }
    if(kept->buf)changed|=memcmp(packet0,kept->data,kept->size)!=0;
    fprintf(stderr,"CLOSE packets=%d frames=%d errors=%d terminal=%d retained_packet=%d retained_frame=%d changed=%d\n",packets,frames,errors,status,kept->size,pic_size,changed);
    av_free(picture0);av_free(packet0);av_packet_free(&kept);av_frame_free(&held);return changed;
}

#include <time.h>
static int64_t elapsed_clock(const struct timespec *t)
{
    return (int64_t)t->tv_sec * 1000000000 + t->tv_nsec;
}

int main(int argc,char **argv)
{
    if(argc>1&&!strcmp(argv[1],"dump")&&argc==4)return dump(argv[2],argv[3]);
    if(argc==8&&!strcmp(argv[1],"bench")){
        unsigned reps=(unsigned)strtoul(argv[7],NULL,10);
        int report_fd = dup(STDOUT_FILENO);
        FILE *report = fdopen(report_fd, "w");
        if (!report || !freopen("/dev/null", "wb", stdout)) return 3;
        struct timespec start,end;
        clock_gettime(CLOCK_MONOTONIC_RAW,&start);
        for(unsigned i=0;i<reps;i++){
            int ret=decode(7,argv);
            if(ret)return ret;
        }
        clock_gettime(CLOCK_MONOTONIC_RAW,&end);
        fprintf(report, "%u %u %lld\n", reps, (unsigned)atoi(argv[5]),
                (long long)(elapsed_clock(&end)-elapsed_clock(&start)));
        fclose(report);
        fprintf(stderr,"VP6_BENCH repeats=%u elapsed_ns=%lld\n",reps,
                (long long)(elapsed_clock(&end)-elapsed_clock(&start)));
        return 0;
    }
    if(argc>1&&!strcmp(argv[1],"decode"))return decode(argc,argv);
    return 2;
}
