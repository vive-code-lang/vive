/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/vvc/dec.h"
#include "libavcodec/vvc/intra.h"
#ifdef VIVE_VVC_LMCS_LOCAL
#include VIVE_VVC_LMCS_LOCAL
#else
#include "vvc_lmcs.h"
#endif

static inline int ff_vive_lmcs_derive(VVCLMCS *lmcs,const H266RawAPS *a,const H266RawSPS *sps)
{
    uint8_t temp[128];
    uint64_t status;
    av_assert0(vive_vvc_lmcs_tables(a ? (const uint8_t *)a->lmcs_delta_abs_cw : NULL,
              a ? sizeof(a->lmcs_delta_abs_cw) : 0,a ? a->lmcs_delta_sign_cw_flag : NULL,
              a ? sizeof(a->lmcs_delta_sign_cw_flag) : 0,(uint8_t *)lmcs,sizeof(*lmcs),temp,sizeof(temp),
              sps->sps_bitdepth_minus8+8,a!=NULL,a?a->lmcs_min_bin_idx:0,a?a->lmcs_delta_max_bin_idx:0,
              a?a->lmcs_delta_abs_crs:0,a?a->lmcs_delta_sign_crs_flag:0,HAVE_BIGENDIAN,
              offsetof(VVCLMCS,min_bin_idx),offsetof(VVCLMCS,max_bin_idx),offsetof(VVCLMCS,pivot),
              offsetof(VVCLMCS,chroma_scale_coeff),offsetof(VVCLMCS,fwd_lut),offsetof(VVCLMCS,inv_lut),
              (int64_t)AVERROR_INVALIDDATA,(int64_t)AVERROR_PATCHWELCOME,&status));
    return status;
}

static inline int ff_vive_lmcs_pixels(uint8_t *dst, ptrdiff_t stride, int w, int h,
                                      const void *lut, int depth)
{
    if (!w || !h)
        return 0;
    const int unit = 1 + (depth > 8);
    const size_t last = (size_t)(h - 1) * (stride < 0 ? -stride : stride);
    const size_t origin = stride < 0 ? last : 0;
    return vive_vvc_lmcs_luma(dst - origin, last + w * unit, lut, (1U << depth) * unit,
                              origin, stride, w, h, depth, HAVE_BIGENDIAN) ? 0 : AVERROR_INVALIDDATA;
}

static inline void ff_vive_lmcs_coeffs(VVCLocalContext *lc,int *v,int w,int h,int x,int y,int depth)
{
    VVCFrameContext *fc=lc->fc;
    const int width=fc->ps.pps->width, height=fc->ps.pps->height, unit=1+(depth>8);
    const ptrdiff_t stride=fc->frame->linesize[LUMA];
    size_t last=(height-1)*(stride<0?-stride:stride),origin=stride<0?last:0;
    VVCLMCS *t=&fc->ps.lmcs;
    uint64_t scale,px,py;
    av_assert0(vive_vvc_lmcs_chroma((uintptr_t)lc,fc->frame->data[LUMA]-origin,last+width*unit,
              (const uint8_t *)t->pivot,sizeof(t->pivot),(const uint8_t *)t->chroma_scale_coeff,
              sizeof(t->chroma_scale_coeff),(uint8_t *)v,w*h*4,origin,stride,width,height,
              fc->ps.sps->ctb_size_y,x,y,(int64_t)lc->lmcs.x_vpdu,(int64_t)lc->lmcs.y_vpdu,
              lc->lmcs.chroma_scale,t->min_bin_idx,t->max_bin_idx,depth,HAVE_BIGENDIAN,&scale,&px,&py));
    lc->lmcs.chroma_scale=scale;
    lc->lmcs.x_vpdu=px;
    lc->lmcs.y_vpdu=py;
}
