/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

static SwsContext *request(int sf,int df)
{
    SwsContext *s=sws_alloc_context();
    if (!s) abort();
    s->src_w=s->dst_w=16;s->src_h=s->dst_h=12;s->src_format=sf;s->dst_format=df;
    s->flags=SWS_POINT;s->threads=1;
    return s;
}
static void aliases(void)
{
    const AVPixFmtDescriptor *d=NULL;
    while((d=av_pix_fmt_desc_next(d))) {
        int fmt=av_pix_fmt_desc_get_id(d);
        for(int side=0;side<2;side++){
            SwsContext *s=request(side?AV_PIX_FMT_GRAY8:fmt,side?fmt:AV_PIX_FMT_GRAY8);
            int status=sws_init_context(s,NULL,NULL);
            SwsInternal *c=sws_internal(s);
            printf("%d/%d rc=%d formats=%d/%d ranges=%d/%d alpha=%d/%d xyz=%d/%d\n",fmt,side,status,
                   s->src_format,s->dst_format,s->src_range,s->dst_range,c->src0Alpha,c->dst0Alpha,c->srcXYZ,c->dstXYZ);
            sws_free_context(&s);
        }
    }
}
int main(int argc,char **argv)
{
    if (argc!=2) return 2;
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1],"formats")) { av_force_cpu_flags(0);aliases();return 0; }
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    int mode=atoi(argv[1]);if(mode<0||mode>=4||fesetround(modes[mode]))return 2;
    SwsContext *a=request(AV_PIX_FMT_XYZ12BE,AV_PIX_FMT_RGB48LE);
    SwsContext *b=request(AV_PIX_FMT_RGB48BE,AV_PIX_FMT_XYZ12LE);
    const int *coeff=sws_getCoefficients(SWS_CS_DEFAULT);
    SwsInternal *c=sws_internal(a);
    av_max_alloc(1);
    int refused=sws_setColorspaceDetails(a,coeff,0,coeff,0,0,65536,65536);
    av_max_alloc(SIZE_MAX);
    int retry=sws_setColorspaceDetails(a,coeff,0,coeff,0,0,65536,65536);
    int second=sws_setColorspaceDetails(b,coeff,0,coeff,0,0,65536,65536);
    if (retry<0||second<0||!c->xyz2rgb.gamma.in)abort();
    const uint16_t *first=c->xyz2rgb.gamma.in;
    int again=ff_sws_fill_xyztables(c);
    uint32_t results[]={refused,retry,second,again,first==c->xyz2rgb.gamma.in,first==sws_internal(b)->xyz2rgb.gamma.in};
    fwrite(results,sizeof results,1,stdout);
    fwrite(c->xyz2rgb.mat,sizeof(c->xyz2rgb.mat),1,stdout);fwrite(c->rgb2xyz.mat,sizeof(c->rgb2xyz.mat),1,stdout);
    fwrite(c->xyz2rgb.gamma.in,2,4096,stdout);fwrite(c->xyz2rgb.gamma.out,2,65536,stdout);
    fwrite(c->rgb2xyz.gamma.in,2,4096,stdout);fwrite(c->rgb2xyz.gamma.out,2,65536,stdout);
    sws_free_context(&a);sws_free_context(&b);
    return 0;
}
