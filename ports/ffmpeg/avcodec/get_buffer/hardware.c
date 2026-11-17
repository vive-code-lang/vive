/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/internal.h"
#include "libavutil/hwcontext.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static int warnings;
static void capture(void *ctx,int level,const char *fmt,va_list args)
{
    if(level==AV_LOG_WARNING && (strstr(fmt,"fixed pool") || strstr(fmt,"extra_hw_frames"))) {
        warnings++; vfprintf(stdout,fmt,args);
    }
}
int main(int argc,char **argv)
{
    const char *name=argc>1?argv[1]:"videotoolbox";
    enum AVHWDeviceType type=av_hwdevice_find_type_by_name(name);
    AVBufferRef *dev=NULL,*frames=NULL;
    AVFrame *f=av_frame_alloc(),*s=av_frame_alloc(),*d=av_frame_alloc(),*retry=av_frame_alloc();
    int rc=av_hwdevice_ctx_create(&dev,type,NULL,NULL,0);
    if(rc<0){fprintf(stderr,"device %s: %d\n",name,rc);return 77;}
    AVHWFramesConstraints *caps=av_hwdevice_get_hwframe_constraints(dev,NULL);
    if(!caps||!caps->valid_hw_formats)return 1;
    frames=av_hwframe_ctx_alloc(dev);if(!frames)return 1;
    AVHWFramesContext *hw=(void*)frames->data;
    hw->format=caps->valid_hw_formats[0];hw->sw_format=AV_PIX_FMT_NV12;
    hw->width=64;hw->height=32;hw->initial_pool_size=2;av_hwframe_constraints_free(&caps);
    if((rc=av_hwframe_ctx_init(frames))<0){fprintf(stderr,"pool: %d\n",rc);return 1;}
    AVCodecInternal internal={0};AVCodecContext ctx={.internal=&internal,.hw_frames_ctx=frames,
        .coded_width=64,.coded_height=32,.extra_hw_frames=7};
    if((rc=avcodec_default_get_buffer2(&ctx,f,0))<0){fprintf(stderr,"get buffer: %d\n",rc);return 1;}
    s->format=AV_PIX_FMT_NV12;s->width=64;s->height=32;if(av_frame_get_buffer(s,32)<0)return 1;
    for(int p=0;p<2;p++)for(int y=0;y<(p?16:32);y++)for(int x=0;x<64;x++)s->data[p][y*s->linesize[p]+x]=5*x+7*y+11*p;
    if((rc=av_hwframe_transfer_data(f,s,0))<0){fprintf(stderr,"upload: %d\n",rc);return 1;}
    d->format=AV_PIX_FMT_NV12;if((rc=av_hwframe_transfer_data(d,f,0))<0){fprintf(stderr,"download: %d\n",rc);return 1;}
    for(int p=0;p<2;p++)for(int y=0;y<(p?16:32);y++)
        if(memcmp(s->data[p]+y*s->linesize[p],d->data[p]+y*d->linesize[p],64))return 1;
    printf("%s %s frame %dx%d, NV12 3072 bytes round-tripped\n",name,av_get_pix_fmt_name(f->format),f->width,f->height);
    AVFrame *shared=av_frame_clone(f);
    if(!shared||av_frame_is_writable(f))return 1;
    int writable=av_frame_make_writable(shared);
    av_frame_unref(d);d->format=AV_PIX_FMT_NV12;
    if(av_hwframe_transfer_data(d,shared,0)<0)return 1;
    for(int p=0;p<2;p++)for(int y=0;y<(p?16:32);y++)
        if(memcmp(s->data[p]+y*s->linesize[p],d->data[p]+y*d->linesize[p],64))return 1;
    printf("shared hardware frame COW=%d, original-writable=%d copy-writable=%d, NV12 preserved\n",
           writable,av_frame_is_writable(f),av_frame_is_writable(shared));
    av_frame_free(&shared);
    ctx.coded_width=61;ctx.coded_height=29;av_log_set_callback(capture);
    for(int i=0;i<2;i++){
        av_max_alloc(1);rc=avcodec_default_get_buffer2(&ctx,retry,0);av_max_alloc(SIZE_MAX);
        printf("refusal %d frame %dx%d warned=%d\n",rc,retry->width,retry->height,warnings);
        if(rc!=AVERROR(ENOMEM)||retry->width!=61||retry->height!=29||warnings!=2)return 1;
        av_frame_unref(retry);
    }
    AVBufferRef *dynamic=av_hwframe_ctx_alloc(dev);if(!dynamic)return 1;
    AVHWFramesContext *other=(void*)dynamic->data;
    other->format=hw->format;other->sw_format=AV_PIX_FMT_NV12;
    other->width=64;other->height=32;if(av_hwframe_ctx_init(dynamic)<0)return 1;
    AVCodecContext dynamic_ctx={.hw_frames_ctx=dynamic,.coded_width=45,.coded_height=15};
    av_max_alloc(1);rc=avcodec_default_get_buffer2(&dynamic_ctx,retry,0);av_max_alloc(SIZE_MAX);
    printf("dynamic refusal %d frame %dx%d warned=%d\n",rc,retry->width,retry->height,warnings);
    if(rc!=AVERROR(ENOMEM)||retry->width!=45||retry->height!=15||warnings!=2)return 1;
    av_buffer_unref(&dynamic);
    av_frame_free(&retry);av_frame_free(&d);av_frame_free(&s);av_frame_free(&f);
    av_buffer_unref(&frames);av_buffer_unref(&dev);return 0;
}
