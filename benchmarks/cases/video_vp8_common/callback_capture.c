// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Build against the configured FFmpeg n8.1.1 stock libraries and private headers.
#include "config.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/vp8.h"
#include "libavutil/intreadwrite.h"
#include <stdio.h>
#include <string.h>
enum { SAMPLES=24 };
struct Edge {uint8_t header[8],before[128],after[128];};
static struct Edge samples[4][SAMPLES];
static unsigned counts[4],rng=14989,clip_id;
static VP8DSPContext original;
static void crop(uint8_t *out,uint8_t *q,ptrdiff_t step,int vertical,int length){
    for(int a=0;a<length;++a)for(int i=-4;i<4;++i){
        int index=vertical?(i+4)*length+a:a*8+i+4;
        out[index]=q[vertical?i*step+a:a*step+i];
    }
}
static struct Edge *select_edge(uint8_t *q,ptrdiff_t step,int family,int vertical,int len,int outer,int limit,int inner,int hev){
    unsigned seen=++counts[family];rng=rng*1664525u+1013904223u;
    unsigned j=seen<=SAMPLES?seen-1:rng%seen;if(j>=SAMPLES)return NULL;
    struct Edge *e=&samples[family][j];memset(e,0xa5,sizeof *e);
    uint8_t h[8]={family,vertical,len,outer,limit,inner,hev,clip_id};memcpy(e->header,h,8);
    crop(e->before,q,step,vertical,len);return e;
}
#define LUMA(NAME,V,OUTER) \
static void NAME(uint8_t *q,ptrdiff_t stride,int limit,int inner,int hev){ \
    struct Edge *e=select_edge(q,stride,OUTER?2:1,V,16,OUTER,limit,inner,hev); \
    original.NAME(q,stride,limit,inner,hev);if(e)crop(e->after,q,stride,V,16); \
}
LUMA(vp8_h_loop_filter16y,0,1) LUMA(vp8_v_loop_filter16y,1,1)
LUMA(vp8_h_loop_filter16y_inner,0,0) LUMA(vp8_v_loop_filter16y_inner,1,0)
#define CHROMA(NAME,V,OUTER) \
static void NAME(uint8_t *u,uint8_t *v,ptrdiff_t stride,int limit,int inner,int hev){ \
    uint8_t *q=(counts[3]&1)?u:v;struct Edge *e=select_edge(q,stride,3,V,8,OUTER,limit,inner,hev); \
    original.NAME(u,v,stride,limit,inner,hev);if(e)crop(e->after,q,stride,V,8); \
}
CHROMA(vp8_h_loop_filter8uv,0,1) CHROMA(vp8_v_loop_filter8uv,1,1)
CHROMA(vp8_h_loop_filter8uv_inner,0,0) CHROMA(vp8_v_loop_filter8uv_inner,1,0)
#define SIMPLE(NAME,V) \
static void NAME(uint8_t *q,ptrdiff_t stride,int limit){ \
    struct Edge *e=select_edge(q,stride,0,V,16,1,limit,0,0);original.NAME(q,stride,limit); \
    if(e)crop(e->after,q,stride,V,16); \
}
SIMPLE(vp8_h_loop_filter_simple,0) SIMPLE(vp8_v_loop_filter_simple,1)
#ifndef VP8_EXTRA_HOOK
#define VP8_EXTRA_HOOK(s) ((void)0)
#endif
static int decode(const char *path,FILE *headers){
    FILE *input=fopen(path,"rb");uint8_t ivf[32],rec[12];if(!input||fread(ivf,1,32,input)!=32||memcmp(ivf,"DKIF",4))return 1;
    const AVCodec *codec=avcodec_find_decoder_by_name("vp8");AVCodecContext *ctx=avcodec_alloc_context3(codec);
    AVPacket *packet=av_packet_alloc();AVFrame *frame=av_frame_alloc();ctx->thread_count=1;ctx->thread_type=0;
    if(avcodec_open2(ctx,codec,NULL)<0)return 2;
    VP8Context *s=ctx->priv_data;original=s->vp8dsp;VP8_EXTRA_HOOK(s);
#define HOOK(name) s->vp8dsp.name=name
    HOOK(vp8_h_loop_filter16y);HOOK(vp8_v_loop_filter16y);HOOK(vp8_h_loop_filter16y_inner);HOOK(vp8_v_loop_filter16y_inner);
    HOOK(vp8_h_loop_filter8uv);HOOK(vp8_v_loop_filter8uv);HOOK(vp8_h_loop_filter8uv_inner);HOOK(vp8_v_loop_filter8uv_inner);
    HOOK(vp8_h_loop_filter_simple);HOOK(vp8_v_loop_filter_simple);
    while(fread(rec,1,12,input)==12){
        int size=AV_RL32(rec);if(av_new_packet(packet,size)<0||fread(packet->data,1,size,input)!=(size_t)size)return 3;
        if(avcodec_send_packet(ctx,packet)<0)return 4;
        while(avcodec_receive_frame(ctx,frame)==0)av_frame_unref(frame);
        int start=s->keyframe?10:3,parts=s->num_coeff_partitions,part_at=start+s->header_partition_size;
        fprintf(headers,"%u %d ",clip_id,size);
        for(int i=0;i<start;++i)fprintf(headers,"%02x",packet->data[i]);
        fprintf(headers," %d %d %d %d %d %d %d %d ",s->keyframe,s->profile,!s->invisible,s->keyframe?ctx->width:0,
            s->keyframe?ctx->height:0,start,s->header_partition_size,parts);
        if(parts==1)fputc('-',headers);
        for(int i=0;i<3*(parts-1);++i)fprintf(headers,"%02x",packet->data[part_at+i]);
        for(int i=0;i<parts;++i)fprintf(headers," %d",s->coeff_partition_size[i]);
        fputc('\n',headers);av_packet_unref(packet);
    }
    avcodec_free_context(&ctx);av_packet_free(&packet);av_frame_free(&frame);fclose(input);return 0;
}
int main(int argc,char **argv){
    if(argc!=5)return 2;FILE *h=fopen(argv[3],"w"),*f=fopen(argv[4],"wb");if(!h||!f)return 3;
    for(clip_id=0;clip_id<2;++clip_id){int err=decode(argv[1+clip_id],h);if(err)return err;}
    for(int i=0;i<4;++i){
        fprintf(stderr,"edge family %d calls %u\n",i,counts[i]);
        unsigned n=counts[i]<SAMPLES?counts[i]:SAMPLES;fwrite(samples[i],sizeof(struct Edge),n,f);
    }
    int a=fclose(h),b=fclose(f);return a||b;
}
