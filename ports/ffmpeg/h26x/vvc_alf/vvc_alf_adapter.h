/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/vvc/dsp.h"
#ifdef VIVE_VVC_ALF_LOCAL
#include VIVE_VVC_ALF_LOCAL
#else
#include "vvc_alf.h"
#endif
typedef struct FFViveALFView { size_t origin,size; } FFViveALFView;

/* The filter receives a pointer to output position (0,0). Its padded source
 * can be read between [xmin,xmax] and [ymin,ymax] on either pitch. */
static FFViveALFView ff_vive_alf_plane(ptrdiff_t stride,int unit,int xmin,int xmax,int ymin,int ymax)
{
    ptrdiff_t first=(stride<0?ymax:ymin)*stride+xmin*unit;
    ptrdiff_t last=(stride<0?ymin:ymax)*stride+(xmax+1)*unit;
    return (FFViveALFView){(size_t)-first,(size_t)(last-first)};
}
static void ff_vive_alf_apply(uint8_t *d,ptrdiff_t ds,const uint8_t *s,ptrdiff_t ss,
                              int w,int h,const int16_t *f,const int16_t *clip,int vb,int depth,int chroma)
{
    int unit=1+(depth>8),radius=chroma?2:3;
    /* FFmpeg visits entire 4x4 classifier tiles. Its caller supplies padded
     * rows and columns where a picture ends inside that tile. */
    w=(w+3)&~3; h=(h+3)&~3;
    FFViveALFView src=ff_vive_alf_plane(ss,unit,-radius,w-1+radius,-radius,h-1+radius);
    FFViveALFView dst=ff_vive_alf_plane(ds,unit,0,w-1,0,h-1);
    size_t count=chroma?6:(w/4)*(h/4)*12;
    av_assert0(vive_vvc_alf_pixels(s-src.origin,src.size,d-dst.origin,dst.size,
        (const uint8_t *)f,count*2,(const uint8_t *)clip,count*2,
        src.origin,dst.origin,ss,ds,w,h,(int64_t)vb,depth,HAVE_BIGENDIAN,chroma));
}
static void ff_vive_alf_cc(uint8_t *d,ptrdiff_t ds,const uint8_t *s,ptrdiff_t ss,int w,int h,
                           int hx,int hy,const int16_t *f,int vb,int depth)
{
    int unit=1+(depth>8);
    FFViveALFView src=ff_vive_alf_plane(ss,unit,-1,((w-1)<<hx)+1,-1,((h-1)<<hy)+2);
    FFViveALFView dst=ff_vive_alf_plane(ds,unit,0,w-1,0,h-1);
    av_assert0(vive_vvc_alf_cross(s-src.origin,src.size,d-dst.origin,dst.size,
        (const uint8_t *)f,7*2,src.origin,dst.origin,ss,ds,w,h,hx,hy,(int64_t)vb,depth,HAVE_BIGENDIAN));
}
static void ff_vive_alf_classes(int *c,int *t,const uint8_t *s,ptrdiff_t stride,
                                int w,int h,int vb,int *grad,int depth)
{
    int unit=1+(depth>8);
    size_t blocks=((w+3)/4)*((h+3)/4);
    FFViveALFView src=ff_vive_alf_plane(stride,unit,-3,w+2,-3,h+2);
    av_assert0(vive_vvc_alf_classify(s-src.origin,src.size,(uint8_t *)grad,(w+4)*(h+4)*4,
        (uint8_t *)c,blocks*4,(uint8_t *)t,blocks*4,src.origin,stride,w,h,(int64_t)vb,depth,HAVE_BIGENDIAN));
}
static void ff_vive_alf_coeffs(int16_t *f,int16_t *clip,const int *c,const int *t,int size,
                               const int16_t *table,const uint8_t *limits,const uint8_t *map,int depth)
{
    unsigned max=0;
    for(int i=0;i<25;i++)if(map[i]>max)max=map[i];
    av_assert0(vive_vvc_alf_coeff((const uint8_t *)c,size*4,(const uint8_t *)t,size*4,
        (const uint8_t *)table,(max+1)*12*2,limits,25*12,map,25,(uint8_t *)f,size*12*2,
        (uint8_t *)clip,size*12*2,depth,HAVE_BIGENDIAN));
}
#define FF_VIVE_ALF_DEPTH(D)                                                  \
static void alf_y_##D(uint8_t *d,ptrdiff_t ds,const uint8_t *s,ptrdiff_t ss, \
             int w,int h,const int16_t *f,const int16_t *c,int vb)            \
{ ff_vive_alf_apply(d,ds,s,ss,w,h,f,c,vb,D,0); }                             \
static void alf_c_##D(uint8_t *d,ptrdiff_t ds,const uint8_t *s,ptrdiff_t ss, \
             int w,int h,const int16_t *f,const int16_t *c,int vb)            \
{ ff_vive_alf_apply(d,ds,s,ss,w,h,f,c,vb,D,1); }                             \
static void alf_cc_##D(uint8_t *d,ptrdiff_t ds,const uint8_t *s,ptrdiff_t ss, \
             int w,int h,int hx,int hy,const int16_t *f,int vb)               \
{ ff_vive_alf_cc(d,ds,s,ss,w,h,hx,hy,f,vb,D); }                              \
static void alf_cls_##D(int *c,int *t,const uint8_t *s,ptrdiff_t stride,int w, \
             int h,int vb,int *g) {ff_vive_alf_classes(c,t,s,stride,w,h,vb,g,D);} \
static void alf_coef_##D(int16_t *f,int16_t *c,const int *k,const int *t,int n, \
             const int16_t *table,const uint8_t *clip,const uint8_t *map)     \
{ ff_vive_alf_coeffs(f,c,k,t,n,table,clip,map,D); }
FF_VIVE_ALF_DEPTH(8)
FF_VIVE_ALF_DEPTH(10)
FF_VIVE_ALF_DEPTH(12)
#undef FF_VIVE_ALF_DEPTH
#define FF_VIVE_SET_ALF(D) do { a->filter[0]=alf_y_##D; a->filter[1]=alf_c_##D; \
    a->filter_cc=alf_cc_##D; a->classify=alf_cls_##D; a->recon_coeff_and_clip=alf_coef_##D; } while (0)
static void ff_vive_vvc_alf_init(VVCALFDSPContext *a,int depth)
{
    switch(depth) {case 10: FF_VIVE_SET_ALF(10);break;case 12: FF_VIVE_SET_ALF(12);break;
                   default: FF_VIVE_SET_ALF(8);break;}
}
#undef FF_VIVE_SET_ALF
