/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_selection.h>
#include <swscale_endian.h>

static SwsInternal *selection_ctx(uint64_t h)
{
    return (SwsInternal *)(uintptr_t)h;
}

static enum AVPixelFormat selection_format(uint64_t h, uint64_t output)
{
    SwsContext *s = &selection_ctx(h)->opts;
    return output ? s->dst_format : s->src_format;
}

#define VIVE_BIND(name, fn) \
bool ff_vive_choose_##name(uint64_t h) { selection_ctx(h)->convert_unscaled = fn; return true; }
VIVE_SWS_ROUTES(VIVE_BIND)
#undef VIVE_BIND

bool ff_vive_choose_yuv_rgb(uint64_t h)
{
    SwsInternal *c = selection_ctx(h);
    c->convert_unscaled = ff_yuv2rgb_get_func_ptr(c);
    return true;
}

bool ff_vive_unscaled_alignment(uint64_t h, uint64_t rows)
{
    selection_ctx(h)->dst_slice_align = rows;
    return true;
}

bool ff_vive_unscaled_bayer_message(uint64_t h)
{
    av_log(selection_ctx(h), AV_LOG_ERROR, "unsupported bayer conversion\n");
    av_assert0(0);
    return false;
}

bool ff_vive_unscaled_rgb_converter(uint64_t h, uint64_t *present)
{
    *present = findRgbConvFn(selection_ctx(h)) != NULL;
    return true;
}

bool ff_vive_unscaled_yuv(uint64_t h, uint64_t out, uint64_t *planar, uint64_t *semi,
                          uint64_t *deep, uint64_t *p01, uint64_t *ple, uint64_t *yuyv, uint64_t *uyvy)
{
    enum AVPixelFormat f = selection_format(h, out);
    *planar = *semi = 0;
    switch (f) {
    case AV_PIX_FMT_YUV410P: *planar = 410; break;
    case AV_PIX_FMT_YUV420P: case AV_PIX_FMT_YUVA420P: *planar = 420; break;
    case AV_PIX_FMT_YUV422P: *planar = 422; break;
    case AV_PIX_FMT_YUV444P: case AV_PIX_FMT_YUVA444P: *planar = 444; break;
    case AV_PIX_FMT_NV12: case AV_PIX_FMT_NV21: *semi = 420; break;
    case AV_PIX_FMT_NV24: case AV_PIX_FMT_NV42: *semi = 444; break;
    default: break;
    }
    *deep = f == AV_PIX_FMT_YUV420P10 || f == AV_PIX_FMT_YUVA420P10 ||
            f == AV_PIX_FMT_YUV420P12 || f == AV_PIX_FMT_YUV420P14 ||
            f == AV_PIX_FMT_YUV420P16 || f == AV_PIX_FMT_YUVA420P16;
    *p01 = f == AV_PIX_FMT_P010 || f == AV_PIX_FMT_P016;
    *ple = f == AV_PIX_FMT_P010LE || f == AV_PIX_FMT_P016LE;
    *yuyv = f == AV_PIX_FMT_YUYV422;
    *uyvy = f == AV_PIX_FMT_UYVY422;
    return true;
}

bool ff_vive_unscaled_rgb(uint64_t h, uint64_t out, uint64_t *rgb, uint64_t *packed,
                          uint64_t *planar, uint64_t *byte, uint64_t *bgr24, uint64_t *words,
                          uint64_t *x2, uint64_t *gbr, uint64_t *native_gbr,
                          uint64_t *rgb24, uint64_t *rgb48)
{
    enum AVPixelFormat f = selection_format(h, out);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(f);
    const AVComponentDescriptor *ch = &desc->comp[0];
    *rgb = !!isAnyRGB(f);
    *packed = !!isPackedRGB(f);
    *planar = isPlanarRGB(f) && !isFloat(f);
    *rgb24 = f == AV_PIX_FMT_RGB24;
    *bgr24 = f == AV_PIX_FMT_BGR24;
    *byte = *rgb24 || *bgr24 || f == AV_PIX_FMT_RGBA || f == AV_PIX_FMT_BGRA ||
            f == AV_PIX_FMT_ARGB || f == AV_PIX_FMT_ABGR;
    *rgb48 = f == AV_PIX_FMT_RGB48;
    *words = *packed && !isFloat(f) && ch->depth == 16 && ch->step == 2 * desc->nb_components;
    *x2 = f == AV_PIX_FMT_X2RGB10LE || f == AV_PIX_FMT_X2BGR10LE;
    *gbr = *planar && !ch->shift && (ch->depth == 8 || ch->depth == 9 || ch->depth == 10 ||
                                      ch->depth == 12 || ch->depth == 14 || ch->depth == 16);
    *native_gbr = *gbr && ch->depth != 9 && (ch->depth == 8 || !!isBE(f) == HAVE_BIGENDIAN);
    return true;
}

bool ff_vive_unscaled_layout(uint64_t h, uint64_t out, uint64_t *depth, uint64_t *bpp,
                             uint64_t *alpha, uint64_t *palette, uint64_t *bayer,
                             uint64_t *gray8, uint64_t *grayf, uint64_t *ayuv)
{
    SwsInternal *c = selection_ctx(h);
    enum AVPixelFormat f = selection_format(h, out);
    *depth = av_pix_fmt_desc_get(f)->comp[0].depth;
    *bpp = out ? c->dstFormatBpp : c->srcFormatBpp;
    *alpha = !!isALPHA(f);
    *palette = !!usePal(f);
    *bayer = !!isBayer(f);
    *gray8 = f == AV_PIX_FMT_GRAY8;
    *grayf = f == AV_PIX_FMT_GRAYF32;
    *ayuv = !!isAYUV(f);
    return true;
}

bool ff_vive_unscaled_copy_traits(uint64_t h, uint64_t out, uint64_t *pyuv,
                                  uint64_t *gray, uint64_t *half, uint64_t *floating,
                                  uint64_t *semi, uint64_t *swapped, uint64_t *hs, uint64_t *vs, uint64_t *packed)
{
    SwsInternal *c = selection_ctx(h);
    enum AVPixelFormat f = selection_format(h, out);
    *pyuv = !!isPlanarYUV(f);
    *gray = isGray(f) && f != AV_PIX_FMT_YA8 && f != AV_PIX_FMT_YA16LE && f != AV_PIX_FMT_YA16BE;
    *half = !!isFloat16(f);
    *floating = !!isFloat(f);
    *semi = !!isSemiPlanarYUV(f);
    *swapped = !!isSwappedChroma(f);
    *hs = out ? c->chrDstHSubSample : c->chrSrcHSubSample;
    *vs = out ? c->chrDstVSubSample : c->chrSrcVSubSample;
    *packed = !!isPacked(f);
    return true;
}

bool ff_vive_unscaled_endian(uint64_t h, uint64_t out, uint64_t *family, uint64_t *bytes)
{
    *family = vive_endian_family(selection_format(h, out), bytes);
    return true;
}
