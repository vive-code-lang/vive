/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_cuvid.h"
#include "libavutil/avassert.h"

#ifdef NVDEC_HAVE_422_SUPPORT
# define CUVID_422(x, fallback) (x)
#else
# define CUVID_422(x, fallback) (fallback)
#endif
#if FF_API_NVDEC_OLD_PIX_FMTS
static const uint32_t cuvid_formats[][3] = {
    { AV_PIX_FMT_NV12, CUVID_422(AV_PIX_FMT_NV16, AV_PIX_FMT_NV12), AV_PIX_FMT_YUV444P },
    { AV_PIX_FMT_P010, CUVID_422(AV_PIX_FMT_P216, AV_PIX_FMT_P010), AV_PIX_FMT_YUV444P16 },
    { AV_PIX_FMT_P016, CUVID_422(AV_PIX_FMT_P216, AV_PIX_FMT_P016), AV_PIX_FMT_YUV444P16 }
};
#else
static const uint32_t cuvid_formats[][3] = {
    { AV_PIX_FMT_NV12, CUVID_422(AV_PIX_FMT_NV16, AV_PIX_FMT_NV12), AV_PIX_FMT_YUV444P },
    { AV_PIX_FMT_P010, CUVID_422(AV_PIX_FMT_P210, AV_PIX_FMT_P010), AV_PIX_FMT_YUV444P10MSB },
    { AV_PIX_FMT_P012, CUVID_422(AV_PIX_FMT_P212, AV_PIX_FMT_P012), AV_PIX_FMT_YUV444P12MSB }
};
#endif
#undef CUVID_422

static int cuvid_software_format(int depth, int is422, int is444, int strict,
                                 enum AVPixelFormat *format, unsigned *row)
{
    uint64_t accepted, selected, sw;
    av_assert0(vive_cuvid_format((const uint8_t *)cuvid_formats, sizeof(cuvid_formats), depth, is422, is444,
                                 strict, HAVE_BIGENDIAN, &accepted, &selected, &sw));
    *format = sw; *row = selected;
    return accepted;
}

static const uint32_t cuvid_outputs[][2] = {
    { AV_PIX_FMT_NV12, cudaVideoSurfaceFormat_NV12 }, { AV_PIX_FMT_P010, cudaVideoSurfaceFormat_P016 },
    { AV_PIX_FMT_P016, cudaVideoSurfaceFormat_P016 }, { AV_PIX_FMT_YUV444P, cudaVideoSurfaceFormat_YUV444 },
    { AV_PIX_FMT_YUV444P16, cudaVideoSurfaceFormat_YUV444_16Bit },
#ifdef NVDEC_HAVE_422_SUPPORT
    { AV_PIX_FMT_NV16, cudaVideoSurfaceFormat_NV16 }, { AV_PIX_FMT_P216, cudaVideoSurfaceFormat_P216 },
#endif
};

static int cuvid_native_format(enum AVPixelFormat sw, cudaVideoSurfaceFormat *output)
{
    uint64_t accepted, value;
    av_assert0(vive_cuvid_sdk_format((const uint8_t *)cuvid_outputs, sizeof(cuvid_outputs), sw, HAVE_BIGENDIAN,
                                     &accepted, &value));
    *output = value;
    return accepted;
}
