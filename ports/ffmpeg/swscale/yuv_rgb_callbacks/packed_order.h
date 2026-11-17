/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vive_sws_yuv_packed_order(uint64_t job,const uint8_t *table,size_t table_bytes,
    const uint8_t *entries,size_t entry_bytes,uint64_t layout,uint64_t bpp,uint64_t kind,
    uint64_t sub,uint64_t width,uint64_t height,uint64_t alpha,uint64_t nv,
    uint64_t rs,uint64_t gs,uint64_t bs,uint64_t as,uint64_t cy,uint64_t rv,
    uint64_t bu,uint64_t gu,uint64_t gv,uint64_t bias);

/* A negative result selects the disjoint worker. */
static int ff_vive_yuv_order(SwsInternal *c,const uint8_t *const src[],const int ss[],
                             int slice_y,uint8_t *const dst[],const int ds[],int kind,
                             ViveYuvRegion r,int layout,int bpp,int sub,int alpha,int nv,int force)
{
    ViveYuvAccess io = {0};
    vive_yuv_input(&io,0,src[0],ss[0],r.height,r.width);
    vive_yuv_input(&io,1,src[1],ss[1],r.chroma,nv ? r.width : r.width / 2);
    if (!nv) vive_yuv_input(&io,2,src[2],ss[2],r.chroma,r.width / 2);
    if (alpha) vive_yuv_input(&io,3,src[3],ss[3],r.height,r.width);
    vive_yuv_output(&io,0,dst[0]+(ptrdiff_t)slice_y*ds[0],ds[0],r.height,r.width*bpp);
    if (!force && !vive_yuv_overlaps(&io) && !(kind == 0 && (r.height & 1))) return -1;
    const int neon = kind == 1;
    const uint8_t *table = (kind == 0 || kind == 4) ? c->yuvTable : NULL;
    size_t bytes = table ? ff_vive_rgb_table_size(c) : 0;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(c->opts.dst_format);
    return vive_sws_yuv_packed_order((uintptr_t)&io,table,bytes,table ? table+bytes : NULL,
        table ? VIVE_YUV_LOOKUP_BYTES : 0,layout,bpp,kind,sub,r.width,r.height,alpha,nv,
        8*desc->comp[0].offset,8*desc->comp[1].offset,8*desc->comp[2].offset,layout==6 || layout==7 ? 0 : 24,
        neon ? c->yuv2rgb_y_coeff : (int16_t)c->yCoeff,neon ? c->yuv2rgb_v2r_coeff : (int16_t)c->vrCoeff,
        neon ? c->yuv2rgb_u2b_coeff : (int16_t)c->ubCoeff,neon ? c->yuv2rgb_u2g_coeff : (int16_t)c->ugCoeff,
        neon ? c->yuv2rgb_v2g_coeff : (int16_t)c->vgCoeff,neon ? c->yuv2rgb_y_offset >> 6 : (int16_t)c->yOffset);
}
