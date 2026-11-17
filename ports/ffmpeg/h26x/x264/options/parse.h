/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "x264_options_api.h"

#if X264_BUILD >= 161
#define XCO_BAD_ALLOC ((uint32_t)X264_PARAM_ALLOC_FAILED)
#else
#define XCO_BAD_ALLOC 0
#endif

static av_always_inline AVCodecContext *xco_codec(uint64_t job)
{
    return (AVCodecContext *)(uintptr_t)job;
}

bool ff_vive_xo_parse(uint64_t job, uint64_t key, uint64_t value, uint64_t *rc)
{
    X264Context *x4 = xco_codec(job)->priv_data;
    *rc = (uint32_t)x264_param_parse(&x4->params, (const char *)(uintptr_t)key, (const char *)(uintptr_t)value);
    return true;
}

bool ff_vive_xo_parse_diagnostic(uint64_t job, uint64_t key, uint64_t value, uint64_t kind)
{
    static const char *const messages[] = { "bad option '%s': '%s'\n", "out of memory parsing option '%s': '%s'\n",
                                             "bad value for '%s': '%s'\n" };
    av_log(xco_codec(job), AV_LOG_ERROR, messages[kind], (const char *)(uintptr_t)key, (const char *)(uintptr_t)value);
    return true;
}

static int parse_opts(AVCodecContext *avctx, const char *key, const char *value)
{
    uint64_t rc;
    av_assert0(vive_x264_parse_option((uintptr_t)avctx, (uintptr_t)key, (uintptr_t)value, (uint32_t)X264_PARAM_BAD_NAME,
               XCO_BAD_ALLOC, X264_BUILD >= 161, (uint32_t)AVERROR(EINVAL), (uint32_t)AVERROR(ENOMEM), &rc));
    return (int32_t)rc;
}

bool ff_vive_xo_parse_piece(uint64_t job, uint64_t start, uint64_t name_len, uint64_t at, uint64_t val_len,
                           uint64_t one, uint64_t *rc)
{
    AVCodecContext *avctx = xco_codec(job);
    const X264Context *x4 = avctx->priv_data;
    char key[4096], text[4096];
    memcpy(key, x4->x264opts + start, name_len); key[name_len] = 0;
    memcpy(text, x4->x264opts + at, val_len); text[val_len] = 0;
    *rc = (uint32_t)parse_opts(avctx, key, one ? "1" : text);
    return true;
}

typedef struct X264PixelBinding { int csp; uint64_t legacy_full; } X264PixelBinding;

static X264PixelBinding xco_format(enum AVPixelFormat value)
{
    static const uint32_t formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVJ420P, AV_PIX_FMT_YUV420P9, AV_PIX_FMT_YUV420P10,
        AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUVJ422P, AV_PIX_FMT_YUV422P10,
        AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUVJ444P, AV_PIX_FMT_YUV444P9, AV_PIX_FMT_YUV444P10,
        AV_PIX_FMT_BGR0, AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB24, AV_PIX_FMT_NV12, AV_PIX_FMT_NV16, AV_PIX_FMT_NV20,
        AV_PIX_FMT_NV21, AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY10,
    };
    static const uint32_t csp[] = {
        X264_CSP_I420, X264_CSP_I422, X264_CSP_I444, X264_CSP_BGRA, X264_CSP_BGR, X264_CSP_RGB,
        X264_CSP_NV12, X264_CSP_NV16,
#ifdef X264_CSP_NV21
        X264_CSP_NV21,
#else
        0,
#endif
#ifdef X264_CSP_I400
        X264_CSP_I400,
#else
        0,
#endif
    };
    uint64_t chosen, full;
    av_assert0(vive_x264_pixel_format((const uint8_t *)formats, sizeof(formats), (const uint8_t *)csp, sizeof(csp),
               (uint32_t)value, HAVE_BIGENDIAN, &chosen, &full));
    return (X264PixelBinding){ chosen, full };
}

static av_always_inline int convert_pix_fmt(enum AVPixelFormat pix_fmt)
{
    return xco_format(pix_fmt).csp;
}
