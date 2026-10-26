/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the identical frame adapter included in the live filter. */
#include "transpose_frame.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static AVFrame *frame(unsigned w,unsigned h,size_t size,int stride,unsigned offset)
{
    AVFrame *f=av_frame_alloc();
    if(!f || !(f->buf[0]=av_buffer_alloc(size))) abort();
    f->width=w; f->height=h; f->linesize[0]=stride; f->data[0]=f->buf[0]->data+offset;
    memset(f->buf[0]->data,0xad,size);
    return f;
}

int main(void)
{
    const int units[]={3,3};
    struct ViveTransposePlane planes[2];
    unsigned accepted=0,refused=0;
    for(int sn=0;sn<2;sn++) for(int dn=0;dn<2;dn++) {
        AVFrame *in=frame(5,3,128,sn ? -17:17,sn ? 34:0);
        AVFrame *out=frame(3,5,128,dn ? -11:11,dn ? 44:0);
        in->data[1]=in->data[0]; in->linesize[1]=in->linesize[0];
        out->data[1]=out->data[0]+64; out->linesize[1]=out->linesize[0];
        if(vive_transpose_prepare(planes,2,in,out,0,0,units)<0) return 1;
        if(vive_transpose_plane(&planes[0],0,2,3)<0 || vive_transpose_plane(&planes[1],2,5,3)<0) return 2;
        accepted++;
        /* Deliberately make two mutable planes overlap inside one ownership ref. */
        out->data[1]=out->data[0]+1;
        if(vive_transpose_prepare(planes,2,in,out,0,0,units)>=0) return 3;
        refused++;
        av_frame_free(&in); av_frame_free(&out);
    }
    AVFrame *in=frame(5,3,49,17,0), *out=frame(3,5,53,11,0);
    /* One-byte-short input or output, and a signed backward span below its owner. */
    in->buf[0]->size=48;
    if(vive_transpose_prepare(planes,1,in,out,0,0,units)>=0) return 4;
    refused++; in->buf[0]->size=49; out->buf[0]->size=52;
    if(vive_transpose_prepare(planes,1,in,out,0,0,units)>=0) return 5;
    refused++; out->buf[0]->size=53; in->linesize[0]=-17;
    if(vive_transpose_prepare(planes,1,in,out,0,0,units)>=0) return 6;
    refused++;
    for(size_t i=0;i<out->buf[0]->size;i++) if(out->buf[0]->data[i]!=0xad) return 7;
    av_frame_free(&in); av_frame_free(&out);
    /* An apparently in-bounds destination can still alias an input plane. */
    in=frame(5,3,128,17,0); out=av_frame_alloc();
    if(!out || !(out->buf[0]=av_buffer_ref(in->buf[0]))) abort();
    out->width=3; out->height=5; out->data[0]=in->buf[0]->data+4; out->linesize[0]=11;
    if(vive_transpose_prepare(planes,1,in,out,0,0,units)>=0) return 8;
    refused++; av_frame_free(&in); av_frame_free(&out);
    printf("{\"accepted_shared_ref_layouts\":%u,\"refused_plane_views\":%u}\n",accepted,refused);
    return 0;
}
