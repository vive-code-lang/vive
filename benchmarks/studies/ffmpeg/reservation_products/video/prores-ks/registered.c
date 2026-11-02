/* Real Kostya registration with signed independent AVBuffer-backed planes and retained packets. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
static uint64_t now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return(uint64_t)t.tv_sec*1000000000+t.tv_nsec;}
static uint8_t *contents(const char *name,size_t *n){FILE *f=fopen(name,"rb");if(!f||fseek(f,0,SEEK_END))exit(41);*n=ftell(f);rewind(f);uint8_t *a=malloc(*n+1);if(fread(a,1,*n,f)!=*n)exit(42);fclose(f);return a;}
static AVFrame *frame(enum AVPixelFormat fmt,int w,int h,const uint8_t *data,int layout,char mode) {
    AVFrame *f=av_frame_alloc();f->format=fmt;f->width=w;f->height=h;
    f->color_primaries=AVCOL_PRI_BT2020;f->color_trc=AVCOL_TRC_SMPTE2084;f->colorspace=AVCOL_SPC_BT2020_NCL;
    if(mode=='t'||mode=='b')f->flags|=AV_FRAME_FLAG_INTERLACED;
    if(mode=='t')f->flags|=AV_FRAME_FLAG_TOP_FIELD_FIRST;
    for(int p=0;p<av_pix_fmt_count_planes(fmt);p++){
        int width=av_image_get_linesize(fmt,w,p);
        int padded=layout==0?0:layout==1?16:layout==5?(p+1)*2+1:(p+1)*18;
        int pitch=width+padded;size_t active=(size_t)(h-1)*pitch+width;
        f->buf[p]=av_buffer_alloc(active+128);if(!f->buf[p])return NULL;
        memset(f->buf[p]->data,0xbc,f->buf[p]->size);
        int neg=layout==1||(layout==3||layout==5)&&(p%2==0);
        f->linesize[p]=neg?-pitch:pitch;
        f->data[p]=f->buf[p]->data+64+(neg?(size_t)(h-1)*pitch:0);
        for(int y=0;y<h;y++)memcpy(f->data[p]+(ptrdiff_t)y*f->linesize[p],data+(size_t)y*width,width);
        data+=(size_t)width*h;
        if(layout==4&&p==2)f->buf[p]->size=active+63;
    }
    return f;
}
static int unchanged(const AVFrame *f,const uint8_t *original){
    for(int p=0;p<av_pix_fmt_count_planes(f->format);p++){
        int width=av_image_get_linesize(f->format,f->width,p);
        for(int y=0;y<f->height;y++)if(memcmp(f->data[p]+(ptrdiff_t)y*f->linesize[p],original+(size_t)y*width,width))return 0;
        original+=(size_t)width*f->height;
    }return 1;
}
static int encode(AVCodecContext *c,AVFrame *f,AVPacket *p,int direct,int *sent){
    if(direct){int got=0;*sent=ffcodec(c->codec)->cb.encode(c,p,f,&got);return *sent<0?*sent:got?0:AVERROR(EAGAIN);}
    *sent=avcodec_send_frame(c,f);if(*sent<0)return *sent;
    return avcodec_receive_packet(c,p);
}
int main(int ac,char **av){
    if(ac!=19)return 40;
    const AVCodec *codec=avcodec_find_encoder_by_name(av[1]);if(!codec)return 43;
    enum AVPixelFormat fmt=av_get_pix_fmt(av[2]);int w=atoi(av[3]),h=atoi(av[4]),profile=atoi(av[5]),layout=atoi(av[7]),loops=atoi(av[10]),direct=!strcmp(av[11],"direct");char mode=av[6][0];
    av_log_set_level(AV_LOG_QUIET);AVCodecContext *c=avcodec_alloc_context3(codec);c->pix_fmt=fmt;c->width=w;c->height=h;c->profile=profile;c->time_base=(AVRational){1,25};c->thread_count=1;c->thread_type=0;
    if(mode!='p')c->flags|=AV_CODEC_FLAG_INTERLACED_DCT;
    if(profile!=-99)av_opt_set_int(c->priv_data,"profile",profile,0);
    av_opt_set_int(c->priv_data,"mbs_per_slice",atoi(av[13]),0);
    av_opt_set_int(c->priv_data,"alpha_bits",atoi(av[14]),0);
    av_opt_set_int(c->priv_data,"bits_per_mb",atoi(av[15]),0);
    av_opt_set_int(c->priv_data,"quant_mat",atoi(av[16]),0);
    c->global_quality=atoi(av[17])*FF_QP2LAMBDA;
    c->thread_count=atoi(av[18]);c->thread_type=c->thread_count>1?FF_THREAD_SLICE:0;
    av_opt_set(c->priv_data,"vendor",av[12],0);int e=avcodec_open2(c,codec,NULL);if(e<0){printf("open %d\n",e);avcodec_free_context(&c);return 0;}
    size_t n;uint8_t *src=contents(av[8],&n);if(n!=av_image_get_buffer_size(fmt,w,h,1))return 44;
    AVFrame *first=frame(fmt,w,h,src,layout,mode),*retry=frame(fmt,w,h,src,layout==4?2:layout,mode);
    AVPacket *pkt=av_packet_alloc(),*held=NULL;if(!first||!retry||!pkt)return 45;
    int sent=0,sent2=0,one=encode(c,first,pkt,direct,&sent),intact=unchanged(first,src),sz=0;uint8_t *expected=NULL;
    if(!one){sz=pkt->size;expected=malloc(sz);memcpy(expected,pkt->data,sz);held=av_packet_clone(pkt);}
    #ifdef VIVE_CAPTURE_PACKETS
    FILE *capture=fopen(av[9],"wb");if(!capture)return 46;
#endif
    av_packet_unref(pkt);uint64_t start=now(),bytes=0,sentinel=0;int last=0;
    for(int i=0;i<loops;i++){
        retry->pts=i+1;last=encode(c,retry,pkt,direct,&sent2);if(last<0)break;
        #ifdef VIVE_CAPTURE_PACKETS
        if(fwrite(pkt->data,1,pkt->size,capture)!=(size_t)pkt->size)return 46;
#endif
        bytes+=pkt->size;sentinel+=pkt->data[pkt->size-1];if(i+1<loops)av_packet_unref(pkt);
    }
    uint64_t elapsed=now()-start;int kept=!held||(held->size==sz&&!memcmp(expected,held->data,sz));
    #ifdef VIVE_CAPTURE_PACKETS
    fclose(capture);
#else
    if(!last&&strcmp(av[9],"-")){FILE *f=fopen(av[9],"wb");if(!f||fwrite(pkt->data,1,pkt->size,f)!=pkt->size)return 46;fclose(f);}
#endif
    printf("open 0 first %d send %d retry %d send %d bytes %d held %d input %d profile %d coded %d\n",one,sent,last,sent2,last<0?0:pkt->size,kept,intact&&unchanged(retry,src),c->profile,c->bits_per_coded_sample);
    printf("clock %"PRIu64" %"PRIu64" %"PRIu64" %d\n",elapsed,bytes,sentinel,loops);
    if(!direct&&!last){av_packet_unref(pkt);int f=avcodec_send_frame(c,NULL);printf("flush %d recv %d\n",f,avcodec_receive_packet(c,pkt));}
    av_packet_free(&held);av_packet_free(&pkt);av_frame_free(&first);av_frame_free(&retry);avcodec_free_context(&c);free(src);free(expected);return 0;
}
