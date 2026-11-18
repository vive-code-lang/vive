/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_format_setup.h>
#include "libavutil/intfloat.h"

static const enum AVPixelFormat swt_formats[] = {
    AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV411P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV440P,
    AV_PIX_FMT_ABGR, AV_PIX_FMT_BGRA, AV_PIX_FMT_ARGB, AV_PIX_FMT_RGBA, AV_PIX_FMT_RGB48BE, AV_PIX_FMT_RGB48LE,
};
static SwsInternal *swt_ctx(uint64_t h) { return sws_internal((SwsContext *)(uintptr_t)h); }
bool ff_vive_swt_wire(uint64_t role, uint64_t *out)
{
    *out=(uint32_t)swt_formats[role]; return true;
}
static int swt_jpeg(int *format)
{
    const enum AVPixelFormat original=*format;
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(original);
    int role=0;
    switch(original) {
    case AV_PIX_FMT_YUVJ420P:role=1;break; case AV_PIX_FMT_YUVJ411P:role=2;break;
    case AV_PIX_FMT_YUVJ422P:role=3;break; case AV_PIX_FMT_YUVJ444P:role=4;break;
    case AV_PIX_FMT_YUVJ440P:role=5;break; default:break;
    }
    uint64_t out,full;
    av_assert0(vive_swt_jpeg((uint32_t)original,role,d && isGray(original) && !isFloat(original),
                             d?d->nb_components:0,d?d->comp[0].depth:0,&out,&full));
    *format=(int)out;return (int)full;
}
bool ff_vive_swt_format(uint64_t h, uint64_t side, uint64_t *value, uint64_t *role)
{
    SwsContext *s=&swt_ctx(h)->opts;
    *value=(uint32_t)(side?s->dst_format:s->src_format);
    switch((enum AVPixelFormat)*value) {
    case AV_PIX_FMT_0BGR:*role=6;break;case AV_PIX_FMT_BGR0:*role=7;break;
    case AV_PIX_FMT_0RGB:*role=8;break;case AV_PIX_FMT_RGB0:*role=9;break;
    case AV_PIX_FMT_XYZ12BE:*role=10;break;case AV_PIX_FMT_XYZ12LE:*role=11;break;
    default:*role=0;break;
    }
    return true;
}
bool ff_vive_swt_publish(uint64_t h,uint64_t side,uint64_t fmt,uint64_t alpha,uint64_t xyz)
{
    SwsInternal *c=swt_ctx(h);
    if(side){ c->opts.dst_format=(int)fmt;c->dst0Alpha|=alpha;c->dstXYZ|=xyz; }
    else { c->opts.src_format=(int)fmt;c->src0Alpha|=alpha;c->srcXYZ|=xyz; }
    return true;
}
bool ff_vive_swt_table_state(uint64_t h,uint64_t *state)
{
    SwsInternal *c=swt_ctx(h);
    *state=!!c->xyz2rgb.gamma.in | ((!!c->srcXYZ || !!c->dstXYZ)<<1); return true;
}
bool ff_vive_swt_copy_matrices(uint64_t h)
{
    SwsInternal *c=swt_ctx(h);
    av_assert0(vive_swt_matrix((uint8_t *)c->xyz2rgb.mat,sizeof(c->xyz2rgb.mat),0,HAVE_BIGENDIAN));
    av_assert0(vive_swt_matrix((uint8_t *)c->rgb2xyz.mat,sizeof(c->rgb2xyz.mat),1,HAVE_BIGENDIAN));
    return true;
}
bool ff_vive_swt_allocate_tables(uint64_t h,uint64_t entries,uint64_t *ready)
{
    SwsInternal *c=swt_ctx(h);
    c->xyz2rgb.gamma.in=av_malloc(entries*sizeof(uint16_t)); *ready=!!c->xyz2rgb.gamma.in; return true;
}
#if !CONFIG_SMALL
static uint16_t swt_xyz_in[4096], swt_rgb_in[4096], swt_xyz_out[65536], swt_rgb_out[65536];
#endif
bool ff_vive_swt_attach_tables(uint64_t h,uint64_t small,uint64_t a,uint64_t b,uint64_t d)
{
    SwsInternal *c=swt_ctx(h);
#if CONFIG_SMALL
    uint16_t *base=c->xyz2rgb.gamma.in;
    c->rgb2xyz.gamma.in=base+a;c->xyz2rgb.gamma.out=base+b;c->rgb2xyz.gamma.out=base+d;
#else
    c->xyz2rgb.gamma.in=swt_xyz_in;c->rgb2xyz.gamma.in=swt_rgb_in;
    c->xyz2rgb.gamma.out=swt_xyz_out;c->rgb2xyz.gamma.out=swt_rgb_out;
#endif
    return true;
}
static void swt_fill(uint16_t *xyz_in,uint16_t *rgb_out,uint16_t *xyz_out,uint16_t *rgb_in)
{
    av_assert0(vive_swt_curves((uint8_t *)xyz_in,4096*sizeof(*xyz_in),(uint8_t *)rgb_out,65536*sizeof(*rgb_out),
                               av_double2int(XYZ_GAMMA),av_double2int(1.0/XYZ_GAMMA),HAVE_BIGENDIAN));
    av_assert0(vive_swt_curves((uint8_t *)rgb_in,4096*sizeof(*rgb_in),(uint8_t *)xyz_out,65536*sizeof(*xyz_out),
                               av_double2int(RGB_GAMMA),av_double2int(1.0/RGB_GAMMA),HAVE_BIGENDIAN));
}
#if !CONFIG_SMALL
static void swt_fill_once(void) { swt_fill(swt_xyz_in,swt_rgb_out,swt_xyz_out,swt_rgb_in); }
#endif
bool ff_vive_swt_build_tables(uint64_t h,uint64_t small)
{
#if CONFIG_SMALL
    SwsInternal *c=swt_ctx(h);
    swt_fill(c->xyz2rgb.gamma.in,c->rgb2xyz.gamma.out,c->xyz2rgb.gamma.out,c->rgb2xyz.gamma.in);
#else
    static AVOnce once=AV_ONCE_INIT;
    ff_thread_once(&once,swt_fill_once);
#endif
    return true;
}
