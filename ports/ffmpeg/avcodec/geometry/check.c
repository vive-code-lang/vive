/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/decode.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static unsigned warnings, align_cases, view_cases, dim_cases;
static void logs(void *s, int level, const char *fmt, va_list a)
{ if (strstr(fmt,"ignoring invalid SAR")) warnings++; }
static void record(const int *row, size_t n) { fwrite(row,sizeof(*row),n,stdout); }
static void align_case(enum AVPixelFormat fmt,enum AVCodecID codec,int lowres,int x,int y,int layout)
{
    AVCodecContext c={.pix_fmt=fmt,.codec_id=codec,.lowres=lowres};
    int cells[AV_NUM_DATA_POINTERS+3],*w,*h,*stride=cells;
    for(size_t i=0;i<sizeof(cells)/sizeof(cells[0]);i++)cells[i]=-77;
    switch(layout){
    case 0: case 3: w=cells+8;h=cells+9;break;
    case 1: case 4: w=h=cells+8;break;
    default: w=cells+1;h=cells+2;break;
    }
    *w=x;*h=y;
    if(layout<3)avcodec_align_dimensions2(&c,w,h,stride);else avcodec_align_dimensions(&c,w,h);
    record(cells,11);align_cases++;
}
static void alignment(void)
{
    static const enum AVCodecID codecs[]={AV_CODEC_ID_NONE,AV_CODEC_ID_BINKVIDEO,AV_CODEC_ID_SVQ1,AV_CODEC_ID_SNOW,
        AV_CODEC_ID_RPZA,AV_CODEC_ID_INTERPLAY_VIDEO,AV_CODEC_ID_SMC,AV_CODEC_ID_CINEPAK,AV_CODEC_ID_JV,AV_CODEC_ID_ARGO,
        AV_CODEC_ID_MJPEG,AV_CODEC_ID_MJPEGB,AV_CODEC_ID_LJPEG,AV_CODEC_ID_SMVJPEG,AV_CODEC_ID_AMV,AV_CODEC_ID_SP5X,
        AV_CODEC_ID_JPEGLS,AV_CODEC_ID_MSZH,AV_CODEC_ID_ZLIB,AV_CODEC_ID_H264,AV_CODEC_ID_VC1,AV_CODEC_ID_WMV3,
        AV_CODEC_ID_VP5,AV_CODEC_ID_VP6,AV_CODEC_ID_VP6F,AV_CODEC_ID_VP6A,AV_CODEC_ID_SVQ3,AV_CODEC_ID_IFF_ILBM};
    static const int shapes[][2]={{1,1},{17,33},{0,15},{-3,19},{INT_MAX-34,INT_MAX-63}};
    const AVPixFmtDescriptor *d=NULL;
    while((d=av_pix_fmt_desc_next(d))){
        enum AVPixelFormat fmt=av_pix_fmt_desc_get_id(d);
        for(size_t id=0;id<sizeof(codecs)/sizeof(*codecs);id++)for(int shape=0;shape<5;shape++)for(int layout=0;layout<5;layout++)
            align_case(fmt,codecs[id],shape==1||shape==3,shapes[shape][0],shapes[shape][1],layout);
    }
    align_case(AV_PIX_FMT_NONE,AV_CODEC_ID_NONE,0,93,77,0);
    align_case(AV_PIX_FMT_NONE,AV_CODEC_ID_H264,0,11,9,1);
}
static void dimensions(void)
{
    const int sizes[][2]={{3,5},{1,1},{127,254},{0,2},{-1,3},{8192,4096},{INT_MAX,3}};
    const AVRational rats[]={{0,1},{1,1},{1,2},{-1,1},{1,0},{0,0},{70,3},{2,INT_MAX},{INT_MAX,2}};
    AVCodecContext c={0};
    for(int l=0;l<5;l++)for(int size=0;size<7;size++)for(int limit=0;limit<3;limit++){
        c.lowres=l;c.max_pixels=limit==2?INT64_MAX:limit?128:0;
        int rc=ff_set_dimensions(&c,sizes[size][0],sizes[size][1]);
        int head[]={rc,c.width,c.height,c.coded_width,c.coded_height};record(head,5);
        for(size_t r=0;r<sizeof(rats)/sizeof(*rats);r++){
            int ret=ff_set_sar(&c,rats[r]);
            int result[]={ret,c.sample_aspect_ratio.num,c.sample_aspect_ratio.den};record(result,3);dim_cases++;
        }
    }
}
static void view(int fmt,int channels,int samples,int alignment,int extent,int refuse)
{
    static uint8_t data[128*1024];
    AVFrame *f=av_frame_alloc();f->nb_samples=samples;f->linesize[0]=77;
    if(refuse)av_max_alloc(1);
    int ret=avcodec_fill_audio_frame(f,channels,fmt,data,extent,alignment);
    if(refuse)av_max_alloc(SIZE_MAX);
    int header[]={ret,f->linesize[0],f->extended_data!=NULL,f->extended_data==f->data};record(header,4);
    for(int i=0;i<AV_NUM_DATA_POINTERS;i++){
        int offset=f->data[i]?(int)(f->data[i]-data):-1;record(&offset,1);
    }
    if(ret>=0 && f->extended_data!=f->data){
        for(int i=AV_NUM_DATA_POINTERS;i<channels;i++){
            int offset=f->extended_data[i]?(int)(f->extended_data[i]-data):-1;record(&offset,1);
        }
    }
    av_frame_free(&f);view_cases++;
}
static void audio(void)
{
    const int channels[]={-1,0,1,2,8,9,21},samples[]={0,7,31,257},alignments[]={0,1,16,63};
    for(int fmt=-1;fmt<=AV_SAMPLE_FMT_NB;fmt++)
        for(int c=0;c<7;c++)for(int n=0;n<4;n++)for(int a=0;a<4;a++){
            int need=av_samples_get_buffer_size(NULL,channels[c],samples[n],fmt,alignments[a]);
            view(fmt,channels[c],samples[n],alignments[a],need-1,0);
            view(fmt,channels[c],samples[n],alignments[a],need,0);
            view(fmt,channels[c],samples[n],alignments[a],INT_MAX,0);
        }
    view(AV_SAMPLE_FMT_S16P,12,32,0,9999,1);
}
int main(int argc,char **argv)
{
    if(argc==2 && !strcmp(argv[1],"unknown-format")){
        AVCodecContext c={.pix_fmt=AV_PIX_FMT_NONE,.codec_id=AV_CODEC_ID_H264};
        int w=11,h=7;avcodec_align_dimensions(&c,&w,&h);printf("aligned=%dx%d\n",w,h);return 0;
    }
    av_log_set_callback(logs);alignment();dimensions();audio();record((int[]){(int)warnings},1);
    fprintf(stderr,"alignment=%u aspect-ratios=%u audio-views=%u warnings=%u\n",align_cases,dim_cases,view_cases,warnings);
    return 0;
}
