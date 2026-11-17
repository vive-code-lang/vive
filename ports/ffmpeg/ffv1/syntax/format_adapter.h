/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"

static int ff_vive_ff1_set_format(FFV1Context *f)
{
    /* Portable selector indices emitted by the Surface format tables. */
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE,
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY9, AV_PIX_FMT_GRAY10, AV_PIX_FMT_GRAY12, AV_PIX_FMT_GRAY14,
        AV_PIX_FMT_GRAY16, AV_PIX_FMT_GRAYF16, AV_PIX_FMT_YA8, AV_PIX_FMT_YAF16,
        AV_PIX_FMT_YUV444P, AV_PIX_FMT_YUV440P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV411P, AV_PIX_FMT_YUV410P,
        AV_PIX_FMT_YUVA444P, AV_PIX_FMT_YUVA422P, AV_PIX_FMT_YUVA420P,
        AV_PIX_FMT_YUV444P9, AV_PIX_FMT_YUV422P9, AV_PIX_FMT_YUV420P9,
        AV_PIX_FMT_YUVA444P9, AV_PIX_FMT_YUVA422P9, AV_PIX_FMT_YUVA420P9,
        AV_PIX_FMT_YUV444P10, AV_PIX_FMT_YUV440P10, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV420P10,
        AV_PIX_FMT_YUVA444P10, AV_PIX_FMT_YUVA422P10, AV_PIX_FMT_YUVA420P10,
        AV_PIX_FMT_YUV444P12, AV_PIX_FMT_YUV440P12, AV_PIX_FMT_YUV422P12, AV_PIX_FMT_YUV420P12,
        AV_PIX_FMT_YUVA444P12, AV_PIX_FMT_YUVA422P12,
        AV_PIX_FMT_YUV444P14, AV_PIX_FMT_YUV422P14, AV_PIX_FMT_YUV420P14,
        AV_PIX_FMT_YUV444P16, AV_PIX_FMT_YUV422P16, AV_PIX_FMT_YUV420P16,
        AV_PIX_FMT_YUVA444P16, AV_PIX_FMT_YUVA422P16, AV_PIX_FMT_YUVA420P16,
        AV_PIX_FMT_0RGB32, AV_PIX_FMT_RGB32,
        AV_PIX_FMT_GBRP9, AV_PIX_FMT_GBRP10, AV_PIX_FMT_GBRAP10, AV_PIX_FMT_GBRP12, AV_PIX_FMT_GBRAP12,
        AV_PIX_FMT_GBRP14, AV_PIX_FMT_GBRAP14, AV_PIX_FMT_GBRP16, AV_PIX_FMT_GBRAP16,
        AV_PIX_FMT_GBRPF16, AV_PIX_FMT_GBRAPF16, AV_PIX_FMT_GBRPF32, AV_PIX_FMT_GBRAPF32,
    };
    static const char *const errors[] = {
        NULL, NULL, "chroma subsampling not supported in this colorspace\n",
        "colorspace not supported\n", "format not supported\n",
    };
    uint64_t selection, packed, wide, diagnostic;

    av_assert0(vive_ff1_pixel_format(f->colorspace, f->avctx->bits_per_raw_sample, f->chroma_planes,
                                     f->chroma_h_shift, f->chroma_v_shift, f->transparency, f->flt,
                                     f->pix_fmt != AV_PIX_FMT_NONE, f->packed_at_lsb, f->use32bit,
                                     &selection, &packed, &wide, &diagnostic));
    if (selection)
        f->pix_fmt = formats[selection];
    f->packed_at_lsb = packed;
    f->use32bit = wide;
    if (diagnostic) {
        if (errors[diagnostic])
            av_log(f->avctx, AV_LOG_ERROR, "%s", errors[diagnostic]);
        return AVERROR(ENOSYS);
    }
    return 0;
}
