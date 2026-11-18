/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libswscale/swscale_internal.h"
#include "../test_picture.h"

int swk_test_type, swk_test_index, swk_test_visits;

static void fatal_log(void *ctx,int level,const char *fmt,va_list ap)
{
    if (level <= AV_LOG_PANIC) vfprintf(stderr,fmt,ap);
}

static void tree(const SwsContext *s, int curves)
{
    if (!s) { printf(" -"); return; }
    const SwsInternal *c=(const SwsInternal *)s;
    printf(" [%dx%d:%d>%dx%d:%d main%d filters%d gamma%d%d%d images%d%d ranges%d%d blend%d inc%d,%d",
           s->src_w,s->src_h,s->src_format,s->dst_w,s->dst_h,s->dst_format,
           c->cascaded_mainindex,c->numDesc,c->is_internal_gamma,!!c->gamma,!!c->inv_gamma,
           !!c->cascaded_tmp[0][0],!!c->cascaded_tmp[1][0],s->src_range,s->dst_range,s->alpha_blend,
           c->lumXInc,c->lumYInc);
    if (curves && c->gamma && c->inv_gamma)
        for (int i=0;i<65536;i++) printf("%04x%04x",c->gamma[i],c->inv_gamma[i]);
    for(int i=0;i<3;i++)tree(c->cascaded_context[i],curves);
    putchar(']');
}

static void scenario(int sf,int df,int sw,int sh,int dw,int dh,int gamma,int blend,int flags,
                     int filters,int ranges,size_t limit,int pixels,int curves)
{
    SwsContext *s=sws_alloc_context();
    if (!s) abort();
    double taps[]={.125,.75,.125};
    SwsVector vec={taps,3};
    SwsFilter f={&vec,&vec,&vec,&vec};
    s->src_w=sw;s->src_h=sh;s->dst_w=dw;s->dst_h=dh;
    s->src_format=sf;s->dst_format=df;s->flags=flags;s->threads=1;
    s->gamma_flag=gamma;s->alpha_blend=blend;s->src_range=ranges&1;s->dst_range=ranges>>1;
    printf("case %d/%d %dx%d-%dx%d gamma%d blend%d flags%d filters%d ranges%d limit%zu\n",
           sf,df,sw,sh,dw,dh,gamma,blend,flags,filters,ranges,limit);fflush(stdout);
    av_max_alloc(limit);
    int ret=sws_init_context(s,filters&1?&f:NULL,filters&2?&f:NULL);
    av_max_alloc(SIZE_MAX);
    printf("result %d",ret);tree(s,curves);putchar('\n');
    if(pixels && ret>=0){
        AVFrame *a=sws_test_picture(sf,sw,sh,0,0);
        /* FFmpeg's direct Bayer YUV writer advances both chroma planes
         * by U's pitch. The Bayer module checks its independent V fix. */
        enum SwsTestPitch pitch=(isBayer(sf) && df==AV_PIX_FMT_YUV420P)?SWS_TEST_EQUAL:SWS_TEST_INDEPENDENT;
        AVFrame *b=sws_test_picture_layout(df,dw,dh,0,1,pitch);
        int n=sws_scale(s,(const uint8_t * const*)a->data,a->linesize,0,sh,b->data,b->linesize);
        printf("pixels %d ",n);
        const AVPixFmtDescriptor *desc=av_pix_fmt_desc_get(df);
        for(int p=0;n>0&&p<av_pix_fmt_count_planes(df);p++){
            int rows=(p==1||p==2)?AV_CEIL_RSHIFT(dh,desc->log2_chroma_h):dh;
            int size=av_image_get_linesize(df,dw,p);
            for(int y=0;y<rows;y++) for(int x=0;x<size;x++) printf("%02x",b->data[p][y*b->linesize[p]+x]);
        }
        putchar('\n');av_frame_free(&a);av_frame_free(&b);
    }
    sws_free_context(&s);
}

int main(int argc,char **argv)
{
    if(argc!=3)return 2;
    int ordinary=!strcmp(argv[2],"ordinary");
    if(!atoi(argv[1]))av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_PANIC); av_log_set_callback(fatal_log);
#ifdef SWK_FAULT_BUILD
    if (!ordinary) return 0;
    for (int kind=1;kind<=3;kind++) {
        swk_test_type=kind;
        int count=0;
        for(int i=0;i<=count;i++){
            swk_test_index=i; swk_test_visits=0;
            scenario(AV_PIX_FMT_RGB24,AV_PIX_FMT_RGB24,24,16,16,8,1,0,SWS_BICUBIC,0,0,SIZE_MAX,0,0);
            printf("fault %d/%d visited=%d\n",kind,i,swk_test_visits);
            if (!i) { count=swk_test_visits; if (!count) abort(); }
        }
    }
    return 0;
#endif
    const AVPixFmtDescriptor *d=NULL;
    while((d=av_pix_fmt_desc_next(d))) {
        int fmt=av_pix_fmt_desc_get_id(d);
        if(!sws_isSupportedInput(fmt)||!isALPHA(fmt))continue;
        int yaf=fmt==AV_PIX_FMT_YAF32LE||fmt==AV_PIX_FMT_YAF32BE;
        if (ordinary ? yaf : strcmp(d->name,argv[2])) continue;
        scenario(fmt,AV_PIX_FMT_RGB24,20,16,17,12,0,SWS_ALPHA_BLEND_UNIFORM,SWS_BILINEAR,0,0,SIZE_MAX,0,0);
    }
    if (!ordinary) return 0;
    const int pairs[][2]={{AV_PIX_FMT_RGB24,AV_PIX_FMT_RGB24},{AV_PIX_FMT_RGBA64LE,AV_PIX_FMT_RGBA64LE},
                          {AV_PIX_FMT_RGBA64LE,AV_PIX_FMT_RGB24},{AV_PIX_FMT_RGB24,AV_PIX_FMT_RGBA64LE},
                          {AV_PIX_FMT_RGBA,AV_PIX_FMT_RGB24},{AV_PIX_FMT_YUVA420P,AV_PIX_FMT_YUV420P},
                          {AV_PIX_FMT_BAYER_BGGR8,AV_PIX_FMT_RGB24},{AV_PIX_FMT_BAYER_RGGB16BE,AV_PIX_FMT_RGB48},
                          {AV_PIX_FMT_BAYER_GBRG8,AV_PIX_FMT_YUV444P},{AV_PIX_FMT_BAYER_GRBG16LE,AV_PIX_FMT_YUV420P}};
    for(int i=0;i<10;i++)for(int scale=0;scale<2;scale++)for(int filters=0;filters<4;filters++){
        int gamma=i<4,blend=i==4||i==5?SWS_ALPHA_BLEND_CHECKERBOARD:SWS_ALPHA_BLEND_NONE;
        scenario(pairs[i][0],pairs[i][1],20,16,scale?12:20,scale?10:16,gamma,blend,SWS_BILINEAR,
                 filters,filters==2?1:0,SIZE_MAX,1,i==0&&scale&&filters==0);
    }
    const size_t limits[]={1,1024,8192,65536,131071,131072,SIZE_MAX};
    for(int i=0;i<7;i++)for(int route=0;route<3;route++)
        scenario(route==0?AV_PIX_FMT_RGBA:route==1?AV_PIX_FMT_BAYER_BGGR8:AV_PIX_FMT_YUVA420P,
                 AV_PIX_FMT_RGB24,24,16,16,8,route==0,route==2?SWS_ALPHA_BLEND_UNIFORM:0,
                 SWS_BICUBIC,0,0,limits[i],0,0);
    for(int i=0;i<2;i++)
        scenario(i?AV_PIX_FMT_YUVA420P:AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV420P,900,65,9,25,0,0,
                 SWS_LANCZOS,0,0,SIZE_MAX,1,0);
    return 0;
}
