/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/vvc/data.h"
#ifdef VIVE_VVC_ITX_LOCAL
#include VIVE_VVC_ITX_LOCAL
#else
#include "vvc_itx.h"
#endif

static inline void ff_vive_vvc_line(int *coeffs, ptrdiff_t stride, size_t nz, int size, const int8_t *matrix)
{
    uint32_t scratch[32];
    size_t tail = (size-1)*(stride < 0 ? -stride : stride);
    size_t origin = stride < 0 ? tail : 0;
    av_assert0(vive_vvc_inverse_line((uint8_t *)(coeffs-origin),(tail+1)*4,(uint8_t *)scratch,sizeof(scratch),
               (const uint8_t *)matrix,matrix ? size*size : 0,origin*4,stride*4,size,nz,!matrix,HAVE_BIGENDIAN));
}

static inline void ff_vive_vvc_lfnst(int *v,const int *u,int nz,int size,int mode,int idx,int bits)
{
    av_assert0(vive_vvc_lfnst((const uint8_t *)u,nz*4,(uint8_t *)v,size*4,
                (const uint8_t *)ff_vvc_lfnst_4x4,sizeof(ff_vvc_lfnst_4x4),
                (const uint8_t *)ff_vvc_lfnst_8x8,sizeof(ff_vvc_lfnst_8x8),
                ff_vvc_lfnst_tr_set_index,sizeof(ff_vvc_lfnst_tr_set_index),
                nz,size,(int64_t)mode,idx,bits,HAVE_BIGENDIAN));
}

static void ff_vive_vvc_bdpcm(int *c,int w,int h,int vertical,int bits)
{
    av_assert0(vive_vvc_bdpcm((uint8_t *)c,w*h*4,w,h,vertical,bits,HAVE_BIGENDIAN));
}
static void ff_vive_vvc_joint(int *dst,const int *src,int w,int h,int sign,int shift)
{
    size_t size=(size_t)w*h*4;
    if (src==dst)
        av_assert0(vive_vvc_joint_inplace((uint8_t *)dst,size,(int64_t)sign,shift,HAVE_BIGENDIAN));
    else
        av_assert0(vive_vvc_joint_residual((const uint8_t *)src,size,(uint8_t *)dst,size,
                                           (int64_t)sign,shift,HAVE_BIGENDIAN));
}
static void ff_vive_vvc_add(uint8_t *d,const int *r,int w,int h,ptrdiff_t stride,int depth)
{
    size_t tail=(h-1)*(stride<0?-stride:stride), origin=stride<0?tail:0;
    av_assert0(vive_vvc_add_residual(d-origin,tail+w*(1+(depth>8)),(const uint8_t *)r,w*h*4,
                                     origin,stride,w,h,depth,HAVE_BIGENDIAN));
}
#define FF_VIVE_VVC_DEPTH(D)                                                 \
static void vv_add_##D(uint8_t *d,const int *r,int w,int h,ptrdiff_t stride)  \
{ ff_vive_vvc_add(d,r,w,h,stride,D); }                                        \
static void vv_act_##D(int *y,int *u,int *v,int w,int h)                     \
{ size_t n=(size_t)w*h*4; av_assert0(vive_vvc_color_transform((uint8_t *)y,n, \
  (uint8_t *)u,n,(uint8_t *)v,n,D+1,HAVE_BIGENDIAN)); }
FF_VIVE_VVC_DEPTH(8)
FF_VIVE_VVC_DEPTH(10)
FF_VIVE_VVC_DEPTH(12)
#undef FF_VIVE_VVC_DEPTH

static inline void ff_vive_vvc_itx_init(VVCItxDSPContext *itx,int depth)
{
#define V(D,tag,N) itx->itx[D][VVC_TX_SIZE_##N]=ff_vvc_inv_##tag##_##N
#define SET(N) V(VVC_DCT2,dct2,N); V(VVC_DCT8,dct8,N); V(VVC_DST7,dst7,N)
    V(VVC_DCT2,dct2,2); SET(4); SET(8); SET(16); SET(32); V(VVC_DCT2,dct2,64);
#undef SET
#undef V
    itx->transform_bdpcm=ff_vive_vvc_bdpcm;
    itx->pred_residual_joint=ff_vive_vvc_joint;
    switch (depth) {
    case 10: itx->add_residual=vv_add_10; itx->adaptive_color_transform=vv_act_10; break;
    case 12: itx->add_residual=vv_add_12; itx->adaptive_color_transform=vv_act_12; break;
    default: itx->add_residual=vv_add_8; itx->adaptive_color_transform=vv_act_8; break;
    }
}
