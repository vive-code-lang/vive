/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_single.h>

/* Child contexts see the caller's optional filters. The axis builder sees the
 * effective filters for this synchronous call. */
typedef struct SwcSingle {
    SwkRequest cascade;
    SwzRequest axes;
    enum AVPixelFormat src, dst;
    const AVPixFmtDescriptor *src_desc, *dst_desc;
} SwcSingle;

static SwcSingle *swsi_request(uint64_t handle) { return (SwcSingle *)(uintptr_t)handle; }

bool ff_vive_swsi_preflight(uint64_t handle, uint64_t flags, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh, uint64_t *status)
{
    *status = (int64_t)swc_preflight(swsi_request(handle)->axes.c, flags, sw, sh, dw, dh);
    return true;
}

bool ff_vive_swsi_formats(uint64_t handle, uint64_t rounder, uint64_t *same, uint64_t *src_float, uint64_t *src_grayf, uint64_t *dst_grayf, uint64_t *dst_gray8, uint64_t *src_alpha, uint64_t *dst_alpha, uint64_t *alpha_enabled)
{
    SwcSingle *r = swsi_request(handle);
    SwsInternal *c = r->axes.c;
    r->src = c->opts.src_format; r->dst = c->opts.dst_format;
    r->src_desc = av_pix_fmt_desc_get(r->src); r->dst_desc = av_pix_fmt_desc_get(r->dst);
    av_assert2(r->src_desc && r->dst_desc);
    c->dstFormatBpp = av_get_bits_per_pixel(r->dst_desc); c->srcFormatBpp = av_get_bits_per_pixel(r->src_desc);
    c->vRounder = rounder;
    *same = r->src == r->dst; *src_float = !!(r->src_desc->flags & AV_PIX_FMT_FLAG_FLOAT);
    *src_grayf = r->src == AV_PIX_FMT_GRAYF32; *dst_grayf = r->dst == AV_PIX_FMT_GRAYF32; *dst_gray8 = r->dst == AV_PIX_FMT_GRAY8;
    *src_alpha = !!isALPHA(r->src); *dst_alpha = !!isALPHA(r->dst); *alpha_enabled = CONFIG_SWSCALE_ALPHA;
    return true;
}

bool ff_vive_swsi_chroma(uint64_t handle, uint64_t *flags, uint64_t *horizontal, uint64_t *vertical)
{
    SwcSingle *r = swsi_request(handle);
    int h, v;
    *flags = (uint32_t)swg_chroma(r->axes.c, (SwsFilter *)r->axes.src, (SwsFilter *)r->axes.dst, &h, &v);
    *horizontal = !!h; *vertical = !!v;
    return true;
}

bool ff_vive_swsi_storage(uint64_t handle, uint64_t sw, uint64_t dw, uint64_t *status, uint64_t *stride, uint64_t *depth)
{
    SwcSingle *r = swsi_request(handle);
    int pitch = 0;
    *status = (int64_t)swg_sample_storage(r->axes.c, sw, dw, r->src_desc->comp[0].depth, r->dst_desc->comp[0].depth,
                                          isAnyRGB(r->src) || r->src == AV_PIX_FMT_PAL8, &pitch);
    *stride = (uint32_t)pitch; *depth = r->axes.c->srcBpc;
    return true;
}

bool ff_vive_swsi_phase(uint64_t handle, uint64_t flags, uint64_t horizontal, uint64_t *status)
{
    SwcSingle *r = swsi_request(handle);
    *status = (int64_t)swg_phase(r->axes.c, flags, r->axes.cpu, horizontal);
    return true;
}

bool ff_vive_swsi_early(uint64_t handle, uint64_t unscaled, uint64_t *status)
{
    return vive_swk_early((uintptr_t)&swsi_request(handle)->cascade, unscaled, (uint32_t)AVERROR(ENOMEM), status);
}

bool ff_vive_swsi_float_table(uint64_t handle)
{
    SwsInternal *c = swsi_request(handle)->axes.c;
    return vive_swg_byte_unit_table((uint8_t *)c->uint2float_lut, sizeof(c->uint2float_lut), AV_HAVE_BIGENDIAN);
}

bool ff_vive_swsi_depth(uint64_t handle, uint64_t depth)
{
    swsi_request(handle)->axes.c->srcBpc = depth;
    return true;
}

bool ff_vive_swsi_blend(uint64_t handle, uint64_t unscaled, uint64_t filtered, uint64_t *status)
{
    SwcSingle *r = swsi_request(handle);
    return vive_swk_blend((uintptr_t)&r->cascade, (uint32_t)alphaless_fmt(r->src), unscaled, filtered,
                          (uint32_t)AVERROR(EINVAL), status);
}

bool ff_vive_swsi_direct(uint64_t handle, uint64_t unscaled, uint64_t filtered, uint64_t flags, uint64_t *status)
{
    return vive_swk_direct((uintptr_t)&swsi_request(handle)->cascade, unscaled, filtered, flags, status);
}

bool ff_vive_swsi_fast(uint64_t handle, uint64_t *inline_mmxext, uint64_t *can_use)
{
    *inline_mmxext = HAVE_MMXEXT_INLINE; *can_use = swsi_request(handle)->axes.c->canMMXEXTBeUsed;
    return true;
}

bool ff_vive_swsi_axis(uint64_t handle, uint64_t vertical, uint64_t flags, uint64_t *status)
{
    *status = (int64_t)swz_pair(&swsi_request(handle)->axes, vertical, flags);
    return true;
}

bool ff_vive_swsi_arch_workspace(uint64_t handle, uint64_t *status)
{
#if HAVE_ALTIVEC
    *status = (int64_t)ff_sws_init_altivec_bufs(swsi_request(handle)->axes.c);
#else
    *status = 0;
#endif
    return true;
}

bool ff_vive_swsi_workspace(uint64_t handle, uint64_t stride, uint64_t alpha, uint64_t *status)
{
    SwcSingle *r = swsi_request(handle);
    SwsInternal *c = r->axes.c;
    uint64_t result;
    if (!vive_swz_workspace((uintptr_t)&r->axes, c->opts.dst_w, stride, c->dstBpc, alpha,
                            FF_ARRAY_ELEMS(c->dither_error), (uint32_t)AVERROR(ENOMEM), &result)) return false;
    *status = (int32_t)result;
    return true;
}

bool ff_vive_swsi_after_axes(uint64_t handle, uint64_t dh)
{
    av_assert0(swsi_request(handle)->axes.c->chrDstH <= (int)dh);
    return true;
}

bool ff_vive_swsi_fallback(uint64_t handle, uint64_t status, uint64_t *result)
{
    return vive_swk_fallback((uintptr_t)&swsi_request(handle)->cascade, (uint32_t)status, (uint32_t)RETCODE_USE_CASCADE,
                             (uint32_t)AVERROR(EINVAL), (uint32_t)AVERROR(ENOMEM), result);
}

bool ff_vive_swsi_log_options(uint64_t handle, uint64_t *count, uint64_t *dest, uint64_t *native_mmxext, uint64_t *native_mmx, uint64_t *native_altivec)
{
    SwcSingle *r = swsi_request(handle);
    *count = FF_ARRAY_ELEMS(scale_algorithms); *dest = r->dst;
    *native_mmxext = !!INLINE_MMXEXT(r->axes.cpu); *native_mmx = !!INLINE_MMX(r->axes.cpu);
    *native_altivec = !!PPC_ALTIVEC(r->axes.cpu);
    return true;
}

bool ff_vive_swsi_log_flag(uint64_t i, uint64_t *flag)
{
    *flag = scale_algorithms[i].flag;
    return true;
}

bool ff_vive_swsi_dither_formats(uint64_t *bgr555, uint64_t *bgr565, uint64_t *rgb444be, uint64_t *rgb444le, uint64_t *bgr444be, uint64_t *bgr444le)
{
    *bgr555 = AV_PIX_FMT_BGR555; *bgr565 = AV_PIX_FMT_BGR565;
    *rgb444be = AV_PIX_FMT_RGB444BE; *rgb444le = AV_PIX_FMT_RGB444LE;
    *bgr444be = AV_PIX_FMT_BGR444BE; *bgr444le = AV_PIX_FMT_BGR444LE;
    return true;
}

bool ff_vive_swsi_log(uint64_t handle, uint64_t idx, uint64_t dither, uint64_t cpu, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh)
{
    static const char *const names[] = {"C", "AltiVec", "MMX", "MMXEXT"};
    SwcSingle *r = swsi_request(handle);
    SwsInternal *c = r->axes.c;
    const char *name = idx < FF_ARRAY_ELEMS(scale_algorithms) ? scale_algorithms[idx].description : "ehh flags invalid?!";
    av_log(c, AV_LOG_INFO, "%s scaler, from %s to %s%s ", name, av_get_pix_fmt_name(r->src),
           dither ? "dithered " : "", av_get_pix_fmt_name(r->dst));
    av_log(c, AV_LOG_INFO, "using %s\n", names[cpu]);
    av_log(c, AV_LOG_VERBOSE, "%dx%d -> %dx%d\n", (int)sw, (int)sh, (int)dw, (int)dh);
    av_log(c, AV_LOG_DEBUG, "lum srcW=%d srcH=%d dstW=%d dstH=%d xInc=%d yInc=%d\n",
           c->opts.src_w, c->opts.src_h, c->opts.dst_w, c->opts.dst_h, c->lumXInc, c->lumYInc);
    av_log(c, AV_LOG_DEBUG, "chr srcW=%d srcH=%d dstW=%d dstH=%d xInc=%d yInc=%d\n",
           c->chrSrcW, c->chrSrcH, c->chrDstW, c->chrDstH, c->chrXInc, c->chrYInc);
    return true;
}

bool ff_vive_swsi_callbacks(uint64_t handle)
{
    SwsInternal *c = swsi_request(handle)->axes.c;
    ff_sws_init_scale(c);
#if defined(CONFIG_LIBVIVE_SWSCALE_OUTPUT) && CONFIG_LIBVIVE_SWSCALE_OUTPUT
    ff_vive_sws_output_bind(c);
#endif
    return true;
}

bool ff_vive_swsi_filters(uint64_t handle, uint64_t *status)
{
    *status = (int64_t)ff_init_filters(swsi_request(handle)->axes.c);
    return true;
}

static int swc_single_context(SwsContext *sws, SwsFilter *source, SwsFilter *target)
{
    SwsFilter empty = {0};
    SwsInternal *c = sws_internal(sws);
    SwcSingle r = { .cascade = { c, source, target },
                    .axes = { c, source ? source : &empty, target ? target : &empty, av_get_cpu_flags() } };
    uint64_t status;
    emms_c();
    av_assert0(vive_swc_single((uintptr_t)&r, (uint32_t)sws->flags, (uint32_t)sws->src_w, (uint32_t)sws->src_h,
                              (uint32_t)sws->dst_w, (uint32_t)sws->dst_h, &status));
    return (int32_t)status;
}
