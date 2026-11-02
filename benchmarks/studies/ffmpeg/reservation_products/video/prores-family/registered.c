/* Exercise the registered decoder with real packet ownership, allocator refusal and frame retention. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/imgutils.h"
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/proresdec.h"
#ifdef PR_TRACE
#include "prores_decoder_vive.h"
static uint64_t calls[3];
struct vive_prores_decode_profile_result __real_vive_prores_decode_profile(uint64_t);
struct vive_prores_decode_profile_result __wrap_vive_prores_decode_profile(uint64_t t){
    calls[0]++;return __real_vive_prores_decode_profile(t);
}
bool __real_vive_prores_decode_frame(uint64_t,const uint8_t*,size_t,uint64_t,uint64_t,uint64_t);
bool __wrap_vive_prores_decode_frame(uint64_t j,const uint8_t*b,size_t n,uint64_t d,uint64_t a,uint64_t s){
    calls[1]++;return __real_vive_prores_decode_frame(j,b,n,d,a,s);
}
struct vive_prores_slice_layout_result __real_vive_prores_slice_layout(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
struct vive_prores_slice_layout_result __wrap_vive_prores_slice_layout(const uint8_t*b,size_t n,uint64_t x,uint64_t y,uint64_t f,uint64_t first,uint64_t top,uint64_t full,uint64_t l,uint64_t u,uint64_t v,uint64_t a){
    calls[2]++;return __real_vive_prores_slice_layout(b,n,x,y,f,first,top,full,l,u,v,a);
}
#endif
static int inject,failures,allocated,released;
#ifdef PR_HW
#include "hardware_mock.h"
#endif
void *__real_av_calloc(size_t,size_t);
void *__wrap_av_calloc(size_t nmemb,size_t size){
    if((inject&16) && size==sizeof(SliceContext)){inject&=~16;failures++;return NULL;}
    return __real_av_calloc(nmemb,size);
}
int __real_ff_hwaccel_frame_priv_alloc(AVCodecContext*,void**);
int __wrap_ff_hwaccel_frame_priv_alloc(AVCodecContext *ctx,void **data){
    if(inject&32){inject&=~32;failures++;return AVERROR(ENOMEM);}
    return __real_ff_hwaccel_frame_priv_alloc(ctx,data);
}
static int allocbuf(AVCodecContext *c,AVFrame *f,int flags){
    if(inject&8){inject&=~8;failures++;return AVERROR(ENOMEM);}
    int ret=avcodec_default_get_buffer2(c,f,flags);
    if(ret>=0)for(int i=0;i<AV_NUM_DATA_POINTERS && f->buf[i];i++)memset(f->buf[i]->data,0x59,f->buf[i]->size);
    return ret;
}
static void packet_drop(void *p,uint8_t *data){(void)p;released++;av_free(data);}
static int32_t word(FILE *f){
    uint8_t b[4];if(fread(b,1,4,f)!=4)exit(9);return b[0]|(b[1]<<8)|(b[2]<<16)|((uint32_t)b[3]<<24);
}
static void pixels(const AVFrame *f, FILE *out) {
    const AVPixFmtDescriptor *desc=av_pix_fmt_desc_get(f->format);
    if(!desc || !f->data[0])exit(10);
    for(int i=0;i<av_pix_fmt_count_planes(f->format);i++){
        int size=av_image_get_linesize(f->format,f->width,i);
        int h=(i==1||i==2)?AV_CEIL_RSHIFT(f->height,desc->log2_chroma_h):f->height;
        for(int y=0;y<h;y++)if(fwrite(f->data[i]+y*f->linesize[i],1,size,out)!=(size_t)size)exit(11);
    }
}
static void state(const AVCodecContext *c,int direct){
    const ProresContext *p=c->priv_data;
    printf("ctx %d %d %d %d %d %d %d %d %d %d %d",c->width,c->height,c->coded_width,c->coded_height,c->profile,
           c->bits_per_raw_sample,c->pix_fmt,c->color_primaries,c->color_trc,c->colorspace,c->color_range);
    if(direct){
        printf(" priv %u %u %u %u %d %d %d %d %d %d %d",p->mb_width,p->mb_height,p->slice_mb_width,p->slice_mb_height,p->slice_count,
               p->frame_type,p->alpha_info,p->first_field,p->scan==p->progressive_scan,p->scan==p->interlaced_scan,!!p->hwaccel_picture_private);
        for(int i=0;p->slices && i<p->slice_count;i++)
            printf(" %u,%u,%u,%u,%d",p->slices[i].mb_x,p->slices[i].mb_y,p->slices[i].mb_count,p->slices[i].data_size,p->slices[i].ret);
        printf(" q");
        for(int i=0;i<64;i++)printf("%02x%02x",p->qmat_luma[i],p->qmat_chroma[i]);
    }
    putchar('\n');
}
static void frame(AVFrame *f,FILE *out,AVFrame *held){
    printf("frame %d %d %d %d %d %d %d %d %d %d\n",f->width,f->height,f->format,f->flags,f->decode_error_flags,
           f->color_primaries,f->color_trc,f->colorspace,f->color_range,!!f->buf[0]);
    pixels(f,out);
    if(!held->buf[0] && av_frame_ref(held,f)<0)exit(13);
}
int main(int argc,char **v){
    if(argc!=4)return 2;
    FILE *t=fopen(v[1],"rb"),*out=fopen(v[3],"wb");if(!t || !out)return 3;
    int direct=atoi(v[2]);uint32_t tag=word(t);int n=word(t);
    av_log_set_level(AV_LOG_QUIET);
    if(getenv("PR_FORCE_PORTABLE"))av_force_cpu_flags(0);
    const AVCodec *decoder=avcodec_find_decoder_by_name("prores");if(!decoder)return 4;
    AVCodecContext *c=avcodec_alloc_context3(decoder);AVFrame *f=av_frame_alloc(),*held=av_frame_alloc();
    c->codec_tag=tag;c->thread_count=1;c->thread_type=0;c->get_buffer2=allocbuf;
    if(avcodec_open2(c,decoder,NULL)<0)return 5;
    for(int i=0;i<n;i++){
        int size=word(t),opt=word(t),got=0;
        AVPacket *p=av_packet_alloc();uint8_t *data=av_mallocz(size+AV_INPUT_BUFFER_PADDING_SIZE);
        if(fread(data,1,size,t)!=(size_t)size)return 6;
        p->buf=av_buffer_create(data,size+AV_INPUT_BUFFER_PADDING_SIZE,packet_drop,NULL,0);p->data=data;p->size=size;
        p->pts=i;p->dts=i;p->duration=1;allocated++;
        c->skip_alpha=!!(opt&1);c->skip_frame=(opt&2)?AVDISCARD_ALL:AVDISCARD_DEFAULT;
        if(opt&4)c->flags|=AV_CODEC_FLAG_GRAY;else c->flags&=~AV_CODEC_FLAG_GRAY;
        inject=opt;av_frame_unref(f);
        if(direct){
            int ret=ffcodec(decoder)->cb.decode(c,f,&got,p);
            printf("call %d %d %d %d\n",i,ret,got,failures);
            if(ret>=0 && got)frame(f,out,held);
        }else{
            int ret=avcodec_send_packet(c,p);
            printf("send %d %d %d\n",i,ret,failures);
            if(ret>=0)while((ret=avcodec_receive_frame(c,f))>=0){frame(f,out,held);av_frame_unref(f);}
            printf("receive %d %d\n",ret,failures);
        }
        state(c,direct);inject=0;av_packet_free(&p);printf("packet drops %d\n",released);
    }
    if(!direct){
        int ret=avcodec_send_packet(c,NULL);printf("flush %d\n",ret);
        while((ret=avcodec_receive_frame(c,f))>=0){frame(f,out,held);av_frame_unref(f);}
        printf("end %d\n",ret);
    }
    av_frame_free(&f);avcodec_free_context(&c);
    printf("finish %d %d %d %d\n",allocated,released,failures,!!held->buf[0]);
    if(allocated!=released)return 7;
    if(held->buf[0])pixels(held,out);
    av_frame_free(&held);fclose(out);fclose(t);
#ifdef PR_TRACE
    fprintf(stderr,"%"PRIu64" %"PRIu64" %"PRIu64"\n",calls[0],calls[1],calls[2]);
#endif
    return 0;
}
