/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Refcounted, padded, independently patterned software planes for public graphs. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/buffer.h"
#include "libavutil/dict.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

static const uint8_t note[]={0xa1,7,3,0xef,11,13,17,19,23,29,31,37,41,43,47,53,0xd9,0x32};
typedef struct FixtureCounts { int pixels,opaque; } FixtureCounts;

static void fixture_release(void *opaque,uint8_t *data)
{
    ++*(int *)opaque;av_free(data);
}

static int fixture_layout(enum AVPixelFormat fmt,int w,int h,int size[4],int rows[4])
{
    const ptrdiff_t unit[4]={1,1,1,1};size_t extent[4];int planes=0;
    av_assert0(!av_image_fill_linesizes(size,fmt,w) && !av_image_fill_plane_sizes(extent,fmt,h,unit));
    for(int p=0;p<4;++p){
        rows[p]=extent[p];
        if(!size[p] && rows[p]){size[p]=rows[p];rows[p]=1;}
        if(rows[p])++planes;
    }
    return planes;
}

static uint8_t fixture_byte(int seed,int plane,int row,int byte)
{
    return (31*seed+47*plane+19*row+7*byte+3)&255;
}

static AVFrame *fixture_frame(enum AVPixelFormat fmt,int w,int h,int orientation,int seed,FixtureCounts *count)
{
    int size[4],rows[4],planes=fixture_layout(fmt,w,h,size,rows);
    AVFrame *f=av_frame_alloc();av_assert0(f);f->format=fmt;f->width=w;f->height=h;
    for(int p=0;p<planes;++p){
        int pitch=size[p]+5+2*p,bytes=32+pitch*rows[p];
        uint8_t *data=av_malloc(bytes);av_assert0(data);memset(data,0xc7,bytes);
        f->buf[p]=av_buffer_create(data,bytes,fixture_release,&count->pixels,0);av_assert0(f->buf[p]);
        f->linesize[p]=(fmt==AV_PIX_FMT_PAL8 && p==1)?0:pitch;
        f->data[p]=data+13;
        if(orientation&(1<<p)){f->data[p]+=(ptrdiff_t)(rows[p]-1)*f->linesize[p];f->linesize[p]=-f->linesize[p];}
        for(int y=0;y<rows[p];++y)for(int x=0;x<size[p];++x)
            f->data[p][(ptrdiff_t)y*f->linesize[p]+x]=fixture_byte(seed,p,y,x);
    }
    f->pts=29+seed;f->duration=7;f->sample_aspect_ratio=(AVRational){3,2};
    f->flags=AV_FRAME_FLAG_KEY|AV_FRAME_FLAG_INTERLACED|AV_FRAME_FLAG_TOP_FIELD_FIRST;
    f->color_range=AVCOL_RANGE_JPEG;av_dict_set(&f->metadata,"origin","checked-input",0);
    AVFrameSideData *side=av_frame_new_side_data(f,AV_FRAME_DATA_SEI_UNREGISTERED,sizeof(note));
    av_assert0(side);memcpy(side->data,note,sizeof(note));
    f->opaque_ref=av_buffer_create(av_memdup(note,sizeof(note)),sizeof(note),fixture_release,&count->opaque,0);
    av_assert0(f->opaque_ref);return f;
}

static void fixture_pixels(const AVFrame *f,int seed,int emit)
{
    int size[4],rows[4],planes=fixture_layout(f->format,f->width,f->height,size,rows);
    for(int p=0;p<planes;++p)for(int y=0;y<rows[p];++y)for(int x=0;x<size[p];++x){
        uint8_t sample=f->data[p][(ptrdiff_t)y*f->linesize[p]+x];av_assert0(sample==fixture_byte(seed,p,y,x));
        if(emit)printf("%02x",sample);
    }
}
