/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_x264.h"

static int vxlookup(const int32_t (*pairs)[2], size_t bytes, int key, int fallback)
{
    uint64_t result;
    av_assert0(vive_x264_lookup((const uint8_t *)pairs, bytes, key, (uint32_t)fallback, HAVE_BIGENDIAN, &result));
    return (int32_t)result;
}

static void X264_log(void *ctx, int level, const char *format, va_list args)
{
    static const int32_t levels[][2] = {
        {X264_LOG_ERROR, AV_LOG_ERROR}, {X264_LOG_WARNING, AV_LOG_WARNING},
        {X264_LOG_INFO, AV_LOG_INFO}, {X264_LOG_DEBUG, AV_LOG_DEBUG}
    };
    int mapped = vxlookup(levels, sizeof(levels), level, -1);
    if (mapped >= 0) av_vlog(ctx, mapped, format, args);
}

static enum AVPixelFormat csp_to_pixfmt(int csp)
{
    static const int32_t formats[][2] = {
#ifdef X264_CSP_I400
        {X264_CSP_I400, AV_PIX_FMT_GRAY8}, {X264_CSP_I400 | X264_CSP_HIGH_DEPTH, AV_PIX_FMT_GRAY10},
#endif
        {X264_CSP_I420, AV_PIX_FMT_YUV420P}, {X264_CSP_I420 | X264_CSP_HIGH_DEPTH, AV_PIX_FMT_YUV420P10},
        {X264_CSP_I422, AV_PIX_FMT_YUV422P}, {X264_CSP_I422 | X264_CSP_HIGH_DEPTH, AV_PIX_FMT_YUV422P10},
        {X264_CSP_I444, AV_PIX_FMT_YUV444P}, {X264_CSP_I444 | X264_CSP_HIGH_DEPTH, AV_PIX_FMT_YUV444P10},
        {X264_CSP_NV12, AV_PIX_FMT_NV12}, {X264_CSP_NV16, AV_PIX_FMT_NV16},
#ifdef X264_CSP_NV21
        {X264_CSP_NV21, AV_PIX_FMT_NV21},
#endif
    };
    return vxlookup(formats, sizeof(formats), csp, AV_PIX_FMT_NONE);
}
