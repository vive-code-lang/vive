/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_sws_rgb_dispatch.h"
#include "swscale_avframe_span.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

typedef struct ViveRgbStorage {
    unsigned kind, order, lanes, big, forbidden;
} ViveRgbStorage;

static ViveRgbStorage vive_rgb_storage(enum AVPixelFormat f)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(f);
    unsigned big = !!(desc->flags & AV_PIX_FMT_FLAG_BE);
    switch (f) {
    case AV_PIX_FMT_RGBA: return (ViveRgbStorage){2, isBGRinInt(f), 0xe4, 0, 0};
    case AV_PIX_FMT_BGRA: return (ViveRgbStorage){2, isBGRinInt(f), 0xc6, 0, 0};
    case AV_PIX_FMT_ARGB: return (ViveRgbStorage){2, isBGRinInt(f), 0x39, 0, 0};
    case AV_PIX_FMT_ABGR: return (ViveRgbStorage){2, isBGRinInt(f), 0x1b, 0, 0};
    case AV_PIX_FMT_AYUV: return (ViveRgbStorage){6, 0, 0xe4, 0, 0};
    case AV_PIX_FMT_VUYA: return (ViveRgbStorage){6, 0, 0x1b, 0, 0};
    case AV_PIX_FMT_VUYX: return (ViveRgbStorage){6, 0, 0x1b, 0, 1};
    case AV_PIX_FMT_UYVA: return (ViveRgbStorage){6, 0, 0x87, 0, 0};
    default:
        if (isRGB48(f)) return (ViveRgbStorage){3, isBGRinInt(f), 0, big, 0};
        if (isRGBA64(f)) return (ViveRgbStorage){4, isBGRinInt(f), 0, big, 0};
        if (isX2RGB(f)) return (ViveRgbStorage){5, f == AV_PIX_FMT_X2BGR10LE, 0, 0, 0};
        if (isRGBinInt(f) || isBGRinInt(f)) return (ViveRgbStorage){1, isBGRinInt(f), 0, big, 0};
        return (ViveRgbStorage){0};
    }
}

static int vive_rgb_alt(enum AVPixelFormat f)
{
    return f == AV_PIX_FMT_RGB32_1 || f == AV_PIX_FMT_BGR32_1;
}

/* The integer key names a storage transform. Bind it to FFmpeg's live row
 * pointer here, after architecture and optional Surface providers initialize. */
static rgbConvFn findRgbConvFn(SwsInternal *c)
{
    enum AVPixelFormat sf = c->opts.src_format, df = c->opts.dst_format;
    ViveRgbStorage s = vive_rgb_storage(sf), d = vive_rgb_storage(df);
    uint64_t key;
    av_assert0(vive_sws_rgb_select(s.kind, d.kind, c->srcFormatBpp, c->dstFormatBpp,
                                   s.order, d.order, s.lanes, d.lanes, s.big, d.big,
                                   s.forbidden, vive_rgb_alt(df),
                                   HAVE_BIGENDIAN, !!(c->opts.flags & SWS_BITEXACT), &key));
    switch (key) {
    case 0x11b: return shuffle_bytes_3210;
    case 0x136: return shuffle_bytes_2130;
    case 0x139: return shuffle_bytes_1230;
    case 0x16c: return shuffle_bytes_0321;
    case 0x187: return shuffle_bytes_3102;
    case 0x193: return shuffle_bytes_3012;
    case 0x1c6: return shuffle_bytes_2103;
    case 0x1c9: return shuffle_bytes_1203;
    case 0x1d2: return shuffle_bytes_2013;
    case 0x202: return rgb48tobgr48_nobswap;
    case 0x203: return rgb48tobgr48_bswap;
    case 0x204: return rgb48to64_nobswap;
    case 0x205: return rgb48to64_bswap;
    case 0x206: return rgb48tobgr64_nobswap;
    case 0x207: return rgb48tobgr64_bswap;
    case 0x208: return rgb64to48_nobswap;
    case 0x209: return rgb64to48_bswap;
    case 0x20a: return rgb64tobgr48_nobswap;
    case 0x20b: return rgb64tobgr48_bswap;
    case 0x210: return x2rgb10to48_nobswap;
    case 0x211: return x2rgb10to48_bswap;
    case 0x212: return x2rgb10tobgr48_nobswap;
    case 0x213: return x2rgb10tobgr48_bswap;
    case 0x214: return x2rgb10to64_nobswap;
    case 0x215: return x2rgb10to64_bswap;
    case 0x216: return x2rgb10tobgr64_nobswap;
    case 0x217: return x2rgb10tobgr64_bswap;
    case 0x31819: return rgb12tobgr12;
    case 0x3181e: return rgb12to15;
    case 0x31e1f: return rgb15tobgr15;
    case 0x31e20: return rgb15to16;
    case 0x31e21: return rgb15tobgr16;
    case 0x31e30: return rgb15to24;
    case 0x31e31: return rgb15tobgr24;
    case 0x31e40: return rgb15to32;
    case 0x31e41: return rgb15tobgr32;
    case 0x3201e: return rgb16to15;
    case 0x3201f: return rgb16tobgr15;
    case 0x32021: return rgb16tobgr16;
    case 0x32030: return rgb16to24;
    case 0x32031: return rgb16tobgr24;
    case 0x32040: return rgb16to32;
    case 0x32041: return rgb16tobgr32;
    case 0x3301e: return rgb24to15;
    case 0x3301f: return rgb24tobgr15;
    case 0x33020: return rgb24to16;
    case 0x33021: return rgb24tobgr16;
    case 0x33031: return rgb24tobgr24;
    case 0x33040: return rgb24to32;
    case 0x33041: return rgb24tobgr32;
    case 0x3401e: return rgb32to15;
    case 0x3401f: return rgb32tobgr15;
    case 0x34020: return rgb32to16;
    case 0x34021: return rgb32tobgr16;
    case 0x34030: return rgb32to24;
    case 0x34031: return rgb32tobgr24;
    default: return NULL;
    }
}

typedef struct ViveRgbSlice {
    rgbConvFn worker;
    const uint8_t *src;
    uint8_t *dst;
    VivePlaneSpan source, target;
    unsigned input, output;
} ViveRgbSlice;

bool ff_vive_rgb_mark(uint64_t raw, uint64_t at)
{
    ViveRgbSlice *job = (void *)(uintptr_t)raw;
    job->dst[(ptrdiff_t)at] = 255;
    return true;
}

bool ff_vive_rgb_bounds(uint64_t raw, uint64_t *sl, uint64_t *sn, uint64_t *dl, uint64_t *dn)
{
    const ViveRgbSlice *j = (void *)(uintptr_t)raw;
    *sl = j->source.low; *sn = j->source.len;
    *dl = j->target.low; *dn = j->target.len;
    return true;
}

bool ff_vive_rgb_run(uint64_t raw, uint64_t s, uint64_t d, uint64_t bytes)
{
    const ViveRgbSlice *j = (void *)(uintptr_t)raw;
    j->worker(j->src + (ptrdiff_t)s, j->dst + (ptrdiff_t)d, (int)bytes);
    return true;
}

/* A shifted endpoint can expose part of one pixel beyond the bound plane.
 * Stage just that boundary pixel for the same live conversion codelet. */
bool ff_vive_rgb_pixel(uint64_t raw, uint64_t source, uint64_t target)
{
    const ViveRgbSlice *j = (void *)(uintptr_t)raw;
    ptrdiff_t s = (ptrdiff_t)source, d = (ptrdiff_t)target;
    _Alignas(32) uint8_t in[32] = {0}, out[32] = {0};
    ptrdiff_t sl = FFMAX(s, j->source.low), dl = FFMAX(d, j->target.low);
    ptrdiff_t sh = FFMIN(s + j->input, j->source.low + (ptrdiff_t)j->source.len);
    ptrdiff_t dh = FFMIN(d + j->output, j->target.low + (ptrdiff_t)j->target.len);
    if (sh > sl) memcpy(in + (sl - s), j->src + sl, sh - sl);
    j->worker(in, out, j->input);
    if (dh > dl) memcpy(j->dst + dl, out + (dl - d), dh - dl);
    return true;
}

/* Shortening an overlapping call can select a different vector tail and
 * overwrite future input. Map both views into one bounded scratch range
 * with the original relative offsets and low address bits. */
bool ff_vive_rgb_overlap(uint64_t raw, uint64_t source, uint64_t target, uint64_t pixels, uint64_t *handled)
{
    const ViveRgbSlice *j = (void *)(uintptr_t)raw;
    ptrdiff_t s = (ptrdiff_t)source, d = (ptrdiff_t)target;
    size_t input = pixels * j->input, output = pixels * j->output;
    uintptr_t sa = (uintptr_t)j->src + (uintptr_t)s, da = (uintptr_t)j->dst + (uintptr_t)d;
    *handled = !(sa + input <= da || da + output <= sa);
    if (!*handled) return true;
    uintptr_t start = FFMIN(sa, da), end = FFMAX(sa + input, da + output);
    unsigned align = start & 31;
    uint8_t *storage = av_mallocz(end - start + align + 32);
    if (!storage) return false;
    uint8_t *copy = storage + align;
    ptrdiff_t sl = FFMAX(s, j->source.low), dl = FFMAX(d, j->target.low);
    ptrdiff_t sh = FFMIN(s + (ptrdiff_t)input, j->source.low + (ptrdiff_t)j->source.len);
    ptrdiff_t dh = FFMIN(d + (ptrdiff_t)output, j->target.low + (ptrdiff_t)j->target.len);
    if (dh > dl) memcpy(copy + (da - start) + (dl - d), j->dst + dl, dh - dl);
    if (sh > sl) memcpy(copy + (sa - start) + (sl - s), j->src + sl, sh - sl);
    j->worker(copy + (sa - start), copy + (da - start), (int)input);
    if (dh > dl) memcpy(j->dst + dl, copy + (da - start) + (dl - d), dh - dl);
    av_free(storage);
    return true;
}

static int rgbToRgbWrapper(SwsInternal *c, const uint8_t *const src[], const int ss[],
                           int y, int rows, uint8_t *const dst[], const int ds[])
{
    enum AVPixelFormat sf = c->opts.src_format, df = c->opts.dst_format;
    int w = c->opts.src_w, is = av_pix_fmt_desc_get(sf)->comp[0].step;
    int os = av_pix_fmt_desc_get(df)->comp[0].step;
    int sa = vive_rgb_alt(sf) && !isRGBA32(df), da = vive_rgb_alt(df) && !isRGBA32(sf);
    ViveRgbSlice job = { .worker = findRgbConvFn(c), .src = src[0],
                         .dst = dst[0] + (ptrdiff_t)y * ds[0], .input = is, .output = os };
    if (!job.worker) {
        av_log(c, AV_LOG_ERROR, "internal error %s -> %s converter\n",
               av_get_pix_fmt_name(sf), av_get_pix_fmt_name(df));
        return rows;
    }
    if (rows <= 0) return rows;
    VivePlaneSpan s = vive_plane_span(rows, ss[0], (size_t)w * is);
    VivePlaneSpan d = vive_plane_span(rows, ds[0], (size_t)w * os);
    /* Public dst[0] describes the complete target. Inter-slice padding
     * belongs to its plane. The source pointer describes only this slice. */
    VivePlaneSpan whole_d = vive_plane_span(c->opts.dst_h, ds[0], (size_t)w * os);
    whole_d.low -= (ptrdiff_t)y * ds[0];
    VivePlaneSpan shifted = d;
    shifted.low += da;
    VivePlaneSpan needed = vive_plane_span_union(d, shifted);
    VivePlaneSpan guaranteed = vive_plane_span_covers(whole_d, needed) ? needed : d;
    shifted = s;
    shifted.low += sa * ALT32_CORR;
    job.source = vive_frame_plane_span(ff_vive_sws_frame(c, 0), 0, job.src, s,
                                       vive_plane_span_union(s, shifted));
    job.target = vive_frame_plane_span(ff_vive_sws_frame(c, 1), 0, job.dst, guaranteed, needed);
    uint64_t count;
    if (!vive_sws_rgb_slice((uintptr_t)&job, w, rows, ss[0], ds[0], is, os,
                           sa, da, HAVE_BIGENDIAN, &count))
        return AVERROR(ENOMEM);
    return count;
}
