/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_cascade.h>
#include "libavutil/intfloat.h"

typedef struct SwkRequest {
    SwsInternal *c;
    SwsFilter *source, *destination;
} SwkRequest;
static SwkRequest *swk_request(uint64_t r) { return (SwkRequest *)(uintptr_t)r; }
static SwsContext *swk_child(uint64_t child) { return (SwsContext *)(uintptr_t)child; }
static enum AVPixelFormat alphaless_fmt(enum AVPixelFormat fmt);

/* Wire format constants and native-endian aliases belong to FFmpeg's ABI. */
static const enum AVPixelFormat swk_formats[] = {
    AV_PIX_FMT_NONE, AV_PIX_FMT_RGB24, AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB48, AV_PIX_FMT_BGR48,
    AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16, AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRP10, AV_PIX_FMT_GBRP12,
    AV_PIX_FMT_GBRP14, AV_PIX_FMT_GBRP16,
    AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
    AV_PIX_FMT_YUV420P9, AV_PIX_FMT_YUV422P9, AV_PIX_FMT_YUV444P9,
    AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P10,
    AV_PIX_FMT_YUV420P16, AV_PIX_FMT_YUV422P16, AV_PIX_FMT_YUV444P16,
    AV_PIX_FMT_RGBA64LE, AV_PIX_FMT_YUVA420P
};
bool ff_vive_swk_wire(uint64_t role, uint64_t *format)
{
    *format = (uint32_t)swk_formats[role]; return true;
}
static enum AVPixelFormat swk_opaque(enum AVPixelFormat fmt)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    uint64_t role;
    av_assert0(vive_swk_opaque(!!isALPHA(fmt),!!isAnyRGB(fmt),!!isPlanar(fmt),!!isFloat(fmt),
                               d->nb_components,d->comp[0].depth,d->comp[0].step,
                               d->comp[0].offset,d->comp[2].offset,d->log2_chroma_w,d->log2_chroma_h,&role));
    return swk_formats[role];
}

bool ff_vive_swk_view(uint64_t r, uint64_t *sw, uint64_t *sh, uint64_t *dw, uint64_t *dh,
                      uint64_t *sf, uint64_t *df, uint64_t *properties)
{
    SwsContext *s = &swk_request(r)->c->opts;
    enum AVPixelFormat a=s->src_format, b=s->dst_format;
    *sw=s->src_w; *sh=s->src_h; *dw=s->dst_w; *dh=s->dst_h; *sf=(uint32_t)a; *df=(uint32_t)b;
    *properties = !!isALPHA(a) | (!!isALPHA(b)<<1) | (!!isBayer(a)<<2) | (!!isBayer16BPS(a)<<3)
                | (!!isFloat(a)<<4) | (!!isFloat(b)<<5) | (!!isAnyRGB(b)<<6)
                | (!!s->gamma_flag<<8) | ((s->src_range==s->dst_range)<<9)
                | ((s->alpha_blend!=SWS_ALPHA_BLEND_NONE)<<10);
    return true;
}
bool ff_vive_swk_image(uint64_t r, uint64_t index, uint64_t w, uint64_t h, uint64_t fmt, uint64_t *code)
{
    SwsInternal *c = swk_request(r)->c;
    *code=(uint32_t)av_image_alloc(c->cascaded_tmp[index],c->cascaded_tmpStride[index],w,h,fmt,64);
    return true;
}
bool ff_vive_swk_open(uint64_t r, uint64_t i, uint64_t sw, uint64_t sh, uint64_t sf,
                      uint64_t dw, uint64_t dh, uint64_t df, uint64_t filters, uint64_t *child)
{
    SwkRequest *p=swk_request(r); SwsInternal *c=p->c;
    c->cascaded_context[i]=sws_getContext(sw,sh,sf,dw,dh,df,c->opts.flags,
                                          (filters&1)?p->source:NULL,(filters&2)?p->destination:NULL,
                                          c->opts.scaler_params);
    *child=(uintptr_t)c->cascaded_context[i]; return true;
}
bool ff_vive_swk_allocate(uint64_t r, uint64_t i, uint64_t sw, uint64_t sh, uint64_t sf,
                          uint64_t dw, uint64_t dh, uint64_t df, uint64_t *child)
{
    SwsInternal *c=swk_request(r)->c;
    c->cascaded_context[i]=alloc_set_opts(sw,sh,sf,dw,dh,df,c->opts.flags,c->opts.scaler_params);
    *child=(uintptr_t)c->cascaded_context[i]; return true;
}
bool ff_vive_swk_initialize(uint64_t r, uint64_t child, uint64_t filters, uint64_t *code)
{
    SwkRequest *p=swk_request(r);
    *code=(uint32_t)sws_init_context(swk_child(child),(filters&1)?p->source:NULL,
                                    (filters&2)?p->destination:NULL); return true;
}
bool ff_vive_swk_child_options(uint64_t r, uint64_t child, uint64_t ranges)
{
    SwsContext *s=&swk_request(r)->c->opts, *out=swk_child(child);
    if (ranges) { out->src_range=s->src_range; out->dst_range=s->dst_range; }
    else out->alpha_blend=s->alpha_blend;
    return true;
}
bool ff_vive_swk_main(uint64_t r, uint64_t index)
{
    swk_request(r)->c->cascaded_mainindex=index; return true;
}
bool ff_vive_swk_clear(uint64_t r, uint64_t index)
{
    swk_request(r)->c->cascaded_context[index]=NULL; return true;
}
bool ff_vive_swk_gamma_value(uint64_t r, uint64_t value)
{
    swk_request(r)->c->gamma_value=av_int2double(value); return true;
}
bool ff_vive_swk_gamma_stage(uint64_t child)
{
    sws_internal(swk_child(child))->is_internal_gamma=1; return true;
}
bool ff_vive_swk_own_curve(uint64_t child, uint64_t inverse, uint64_t exponent, uint64_t *ready)
{
    SwsInternal *c=sws_internal(swk_child(child));
    uint16_t **table=inverse?&c->inv_gamma:&c->gamma;
    *table=av_malloc(65536*sizeof(**table));
    *ready=!!*table;
    if (*table) av_assert0(vive_swk_curve((uint8_t *)*table,65536*sizeof(**table),exponent,HAVE_BIGENDIAN));
    return true;
}
bool ff_vive_swk_rebuild_gamma(uint64_t child, uint64_t *code)
{
    SwsInternal *c=sws_internal(swk_child(child));
    ff_free_filters(c); *code=(uint32_t)ff_init_filters(c); return true;
}
bool ff_vive_swk_destroy(uint64_t r, uint64_t i)
{
    sws_free_context(&swk_request(r)->c->cascaded_context[i]); return true;
}
bool ff_vive_swk_opaque_format(uint64_t r, uint64_t *fmt)
{
    *fmt=(uint32_t)alphaless_fmt(swk_request(r)->c->opts.src_format); return true;
}
bool ff_vive_swk_converter(uint64_t r, uint64_t alpha, uint64_t *present)
{
    SwsInternal *c=swk_request(r)->c;
    if (alpha) c->convert_unscaled=ff_sws_alphablendaway;
    else ff_get_unscaled_swscale(c);
    *present=!!c->convert_unscaled; return true;
}
bool ff_vive_swk_show_converter(uint64_t r, uint64_t alpha)
{
    SwsInternal *c=swk_request(r)->c;
    av_log(c,AV_LOG_INFO,alpha?"using alpha blendaway %s -> %s special converter\n"
                              :"using unscaled %s -> %s special converter\n",
           av_get_pix_fmt_name(c->opts.src_format),av_get_pix_fmt_name(c->opts.dst_format));
    return true;
}
