/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_format.h>

static uint64_t fmt_ratio(AVRational r)
{
    return (uint32_t)r.num | (uint64_t)(uint32_t)r.den << 32;
}

static AVRational frame_unpack(uint64_t q)
{
    return (AVRational){ (int32_t)q, (int32_t)(q >> 32) };
}

static int fmt_capability(unsigned category, int value, bool feature)
{
    uint64_t ok;
    av_assert0(vive_sws_fmt_capability(category, value, feature, &ok));
    return ok;
}

int sws_isSupportedInput(enum AVPixelFormat fmt) { return fmt_capability(0, fmt, false); }
int sws_isSupportedOutput(enum AVPixelFormat fmt) { return fmt_capability(1, fmt, false); }
int sws_isSupportedEndiannessConversion(enum AVPixelFormat fmt) { return fmt_capability(2, fmt, false); }

int sws_test_format(enum AVPixelFormat fmt, int output)
{
    return fmt_capability(!!output, fmt, false);
}
int sws_test_hw_format(enum AVPixelFormat fmt)
{
    return fmt_capability(3, fmt, CONFIG_VULKAN);
}
int sws_test_colorspace(enum AVColorSpace space, int output)
{
    return fmt_capability(4, space, false);
}
int sws_test_primaries(enum AVColorPrimaries prim, int output)
{
    return fmt_capability(5, prim, false);
}

static bool frame_eotf(enum AVColorTransferCharacteristic trc, int output)
{
    return (output ? av_csp_itu_eotf_inv(trc) : av_csp_itu_eotf(trc)) != NULL;
}

int sws_test_transfer(enum AVColorTransferCharacteristic trc, int output)
{
    return fmt_capability(6, trc, frame_eotf(trc, output));
}

int ff_test_fmt(const SwsFormat *f, int output)
{
    uint64_t ok;
    av_assert0(vive_sws_fmt_admit(f->width, f->height, f->format, !!output, f->csp,
                                  f->color.prim, f->color.trc, f->hw_format, f->range, f->loc,
                                  frame_eotf(f->color.trc, output), CONFIG_VULKAN, &ok));
    return ok;
}

static void frame_dynamic(SwsFormat *f, const AVDynamicHDRPlus *hdr)
{
    const AVHDRPlusColorTransformParams *p = &hdr->params[0];
    const AVLumaCoefficients *c = av_csp_luma_coeffs_from_avcsp(f->csp);
    uint64_t peak, mean;
    av_assert0(vive_sws_fmt_hdr((const uint8_t *)p->distribution_maxrgb, sizeof(p->distribution_maxrgb),
                                HAVE_BIGENDIAN, hdr->num_windows, hdr->application_version,
                                p->num_distribution_maxrgb_percentiles, sizeof(AVHDRPlusPercentile),
                                offsetof(AVHDRPlusPercentile, percentile),
                                c != NULL, c ? fmt_ratio(c->cr) : 0,
                                c ? fmt_ratio(c->cg) : 0, c ? fmt_ratio(c->cb) : 0,
                                fmt_ratio(p->maxscl[0]), fmt_ratio(p->maxscl[1]),
                                fmt_ratio(p->maxscl[2]), fmt_ratio(p->average_maxrgb),
                                &peak, &mean));
    f->color.frame_peak = frame_unpack(peak);
    f->color.frame_avg = frame_unpack(mean);
}

SwsFormat ff_fmt_from_frame(const AVFrame *frame, int field)
{
    enum AVPixelFormat pixel = frame->format, hardware = AV_PIX_FMT_NONE;
#if CONFIG_UNSTABLE
    if (frame->hw_frames_ctx) {
        const AVHWFramesContext *hw = (const AVHWFramesContext *)frame->hw_frames_ctx->data;
        hardware = pixel;
        pixel = hw->sw_format;
    }
#endif
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(pixel);
    av_assert0(d);
    const unsigned family = !!(d->flags & (AV_PIX_FMT_FLAG_RGB | AV_PIX_FMT_FLAG_PAL | AV_PIX_FMT_FLAG_BAYER)) |
                            !!(d->flags & AV_PIX_FMT_FLAG_XYZ) << 1 | !!(d->flags & AV_PIX_FMT_FLAG_FLOAT) << 2;
    const unsigned interlaced = !!(frame->flags & AV_FRAME_FLAG_INTERLACED);
    uint64_t height, csp, range, loc, prim, trc, max_nits, absolute_black;
    av_assert0(vive_sws_fmt_frame(frame->format, family, d->nb_components, d->log2_chroma_h | d->log2_chroma_w,
                                  interlaced, field, frame->height, frame->colorspace, frame->color_range,
                                  frame->chroma_location, frame->color_primaries, frame->color_trc,
                                  &height, &csp, &range, &loc, &prim, &trc, &max_nits, &absolute_black));
    SwsFormat f = {
        .width = frame->width, .height = height, .interlaced = interlaced, .format = pixel,
        .hw_format = hardware, .desc = d, .csp = csp, .range = range, .loc = loc,
        .color = { .prim = prim, .trc = trc, .min_luma = Q0, .max_luma = Q((int)max_nits) },
    };
    const AVColorPrimariesDesc *p = av_csp_primaries_desc_from_id(f.color.prim);
    if (p) f.color.gamut = p->prim;
    const AVFrameSideData *sd = av_frame_get_side_data(frame, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA);
    if (sd) {
        const AVMasteringDisplayMetadata *m = (const AVMasteringDisplayMetadata *)sd->data;
        if (m->has_luminance) {
            f.color.min_luma = m->min_luminance;
            f.color.max_luma = m->max_luminance;
        }
        if (m->has_primaries) {
            f.color.gamut.r = (AVCIExy){ m->display_primaries[0][0], m->display_primaries[0][1] };
            f.color.gamut.g = (AVCIExy){ m->display_primaries[1][0], m->display_primaries[1][1] };
            f.color.gamut.b = (AVCIExy){ m->display_primaries[2][0], m->display_primaries[2][1] };
        }
    }
    sd = av_frame_get_side_data(frame, AV_FRAME_DATA_DYNAMIC_HDR_PLUS);
    if (sd) frame_dynamic(&f, (const AVDynamicHDRPlus *)sd->data);
    if (absolute_black)
        f.color.min_luma = Q0;
    return f;
}

static bool frame_infer(SwsColor *color, const SwsColor *ref)
{
    uint64_t gamut, luma;
    av_assert0(vive_sws_fmt_infer(color->prim, color->trc, ref->prim, ref->trc, &gamut, &luma));
    if (gamut == 1) {
        color->prim = ref->prim;
        color->gamut = ref->gamut;
    } else if (gamut == 2) {
        color->prim = AVCOL_PRI_BT709;
        color->gamut = av_csp_primaries_desc_from_id(color->prim)->prim;
    }
    if (luma == 1) {
        color->trc = ref->trc;
        color->min_luma = ref->min_luma;
        color->max_luma = ref->max_luma;
    } else if (luma == 2) {
        color->trc = AVCOL_TRC_BT709;
        color->min_luma = Q0;
        color->max_luma = Q(203);
    }
    return gamut || luma;
}

bool ff_infer_colors(SwsColor *src, SwsColor *dst)
{
    bool missing = frame_infer(dst, src);
    return frame_infer(src, dst) || missing;
}

typedef struct FrameKey {
    int32_t fields[9];
    AVRational q[8];
} FrameKey;

static FrameKey frame_key(const SwsFormat *f)
{
    const SwsColor *c = &f->color;
    return (FrameKey){ { f->width, f->height, f->interlaced, f->format, f->range, f->csp,
                         f->loc, c->prim, c->trc }, { c->min_luma, c->max_luma, c->gamut.r.x,
                         c->gamut.r.y, c->gamut.g.x, c->gamut.g.y, c->gamut.b.x, c->gamut.b.y } };
}

typedef struct FormatProbe {
    const AVFrame *dst, *src;
    int output;
} FormatProbe;

bool ff_vive_sws_fmt_probe_field(uint64_t state, uint64_t field, uint64_t *accepted, uint64_t *more)
{
    const FormatProbe *p = (const FormatProbe *)(uintptr_t)state;
    SwsFormat dst = ff_fmt_from_frame(p->dst, field);
    *more = dst.interlaced;
    if (p->src) {
        SwsFormat src = ff_fmt_from_frame(p->src, field);
        FrameKey a = frame_key(&dst), b = frame_key(&src);
        return vive_sws_fmt_equal((const uint8_t *)&a, sizeof(a), (const uint8_t *)&b,
                                  sizeof(b), HAVE_BIGENDIAN, accepted);
    }
    *accepted = ff_test_fmt(&dst, p->output);
    return true;
}

static int frame_probe(FormatProbe p)
{
    uint64_t yes;
    av_assert0(vive_sws_fmt_visit((uintptr_t)&p, &yes));
    return yes;
}

int sws_test_frame(const AVFrame *frame, int output)
{
    return frame_probe((FormatProbe){ .dst = frame, .output = output });
}

int sws_is_noop(const AVFrame *dst, const AVFrame *src)
{
    return frame_probe((FormatProbe){ .dst = dst, .src = src });
}
