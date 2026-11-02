/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "codec.h"
#include "../webp/webp.h"
#include "vive_core.h"

bool vive_vp8_key_raster(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                         uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                         uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t *);
bool vive_vp8_crop(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_vp8_alpha_info(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_vp8_alpha_image(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_vp8_alpha_restore(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static bool independent(const uint8_t *src,size_t size,uint8_t *dst,size_t cap,uint64_t *n)
{
    return vv_byte_range_valid(src,size) && vv_byte_range_valid(dst,cap) && vv_byte_range_valid(n,sizeof *n) &&
           !vv_byte_ranges_overlap(src,size,dst,cap) && !vv_byte_ranges_overlap(src,size,n,sizeof *n) &&
           !vv_byte_ranges_overlap(dst,cap,n,sizeof *n);
}

static bool alpha_plane(const uint8_t *src,size_t len,uint8_t *dst,uint64_t w,uint64_t h)
{
    uint64_t method,filter,n;
    if(!vive_vp8_alpha_info(src,len,w,h,&method,&filter)) return false;
    const uint8_t *samples=src+1;
    size_t size=len-1;
    uint8_t *packet=NULL,*rgba=NULL;
    bool ok=true;
    if(method) {
        packet=malloc(len+25);rgba=malloc((size_t)(w*h*4));
        ok=packet && rgba && vive_vp8_alpha_image(src,len,packet,len+25,w,h,&n) &&
           webp_decode_rgba(packet,(size_t)n,rgba,(size_t)(w*h*4),&n);
        samples=rgba;size=(size_t)(w*h*4);
    }
    ok=ok && vive_vp8_alpha_restore(samples,size,dst,(size_t)(w*h),w,h,method,filter,&n);
    free(rgba);free(packet);
    return ok;
}

static bool keyframe(const uint8_t *src,size_t size,const uint8_t *alpha,size_t alpha_size,
                     uint8_t *dst,size_t cap,uint64_t *written)
{
    uint64_t key,version,show,w,h,control,part_size;
    if(!vive_vp8_header(src,size,&key,&version,&show,&w,&h,&control,&part_size) || !key) return false;
    size_t cw=(size_t)((w+1)/2),ch=(size_t)((h+1)/2),y_size=(size_t)(w*h),c_size=cw*ch;
    size_t total=y_size+2*c_size+(alpha_size ? y_size : 0);
    if(total>cap) return false;
    size_t cols=(size_t)((w+15)/16),rows=(size_t)((h+15)/16),blocks=cols*rows;
    size_t luma=blocks*256,chroma=blocks*64;
    uint8_t cfg[1184],coeff[800],edge[64],parts[64],states[64];
    uint8_t *work=malloc(blocks*32+(cols+1)*9+luma+2*chroma);
    uint8_t *output=malloc(total);
    bool ok=work && output;
    if(ok) {
        uint8_t *context=work+blocks*32,*y=context+(cols+1)*9;
        uint8_t *u=y+luma,*v=u+chroma;
        uint64_t n;
        ok=vive_vp8_key_raster(src,size,cfg,sizeof cfg,work,blocks*32,context,(cols+1)*9,coeff,sizeof coeff,
                              edge,sizeof edge,parts,sizeof parts,states,sizeof states,y,luma,u,chroma,v,chroma,&n) &&
           vive_vp8_crop(y,luma,output,y_size,cols*16,w,h,&n) &&
           vive_vp8_crop(u,chroma,output+y_size,c_size,cols*8,cw,ch,&n) &&
           vive_vp8_crop(v,chroma,output+y_size+c_size,c_size,cols*8,cw,ch,&n);
        if(ok && alpha_size) ok=alpha_plane(alpha,alpha_size,output+y_size+2*c_size,w,h);
        if(ok) { memcpy(dst,output,total);*written=total; }
    }
    free(output);free(work);
    return ok;
}

bool vp8_decode_key(const uint8_t *src,size_t size,uint8_t *dst,size_t cap,uint64_t *written)
{
    return independent(src,size,dst,cap,written) && keyframe(src,size,NULL,0,dst,cap,written);
}

bool vp8_decode_webp(const uint8_t *src,size_t size,uint8_t *dst,size_t cap,uint64_t *written)
{
    uint64_t offset,n,alpha,an;
    return independent(src,size,dst,cap,written) &&
           vive_vp8_webp_packet(src,size,&offset,&n,&alpha,&an) &&
           keyframe(src+offset,(size_t)n,src+alpha,(size_t)an,dst,cap,written);
}
