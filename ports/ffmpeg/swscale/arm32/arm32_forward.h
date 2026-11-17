/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_arm32.h"
#include "planes.h"
#include "libavutil/avassert.h"

static int ff_vive_arm_yuv_rgb(SwsInternal *c, const uint8_t *const src[], const int ss[],
                               int y, int h, uint8_t *const dst[], const int ds[])
{
    SwsArmPlanes image = {0};
    const int layout = c->opts.src_format == AV_PIX_FMT_NV12 ? 0 : c->opts.src_format == AV_PIX_FMT_NV21 ? 1 :
                       c->opts.src_format == AV_PIX_FMT_YUV420P ? 2 : 3;
    const int rows = layout == 3 ? h : FFALIGN(h, 2), w = c->opts.src_w;
    const int chroma = layout == 3 ? h : AV_CEIL_RSHIFT(h, 1);
    const AVFrame *from = ff_vive_sws_frame(c, 0);
    const AVPixFmtDescriptor *to = av_pix_fmt_desc_get(c->opts.dst_format);
    image.src[0] = ff_vive_arm_plane(from, 0, src[0], ss[0], 0, h, w, rows, w);
    for (int p = 1; p <= (layout < 2 ? 1 : 2); p++) {
        int width = layout < 2 ? w : w / 2;
        image.src[p] = ff_vive_arm_plane(from, p, src[p], ss[p], 0, chroma, width, chroma, width);
    }
    image.dst[0] = ff_vive_arm_plane(ff_vive_sws_frame(c, 1), 0, dst[0], ds[0], (ptrdiff_t)y * ds[0],
                                    c->opts.dst_h, (size_t)w * 4, rows, (size_t)w * 4);
    av_assert0(vive_sws_arm_yuv_rgb((uintptr_t)&image, w, h, layout, to->comp[0].offset * 8,
                                   to->comp[1].offset * 8, to->comp[2].offset * 8,
                                   UINT64_C(255) << (to->comp[3].offset * 8), c->yuv2rgb_y_coeff,
                                   c->yuv2rgb_v2r_coeff, c->yuv2rgb_u2b_coeff, c->yuv2rgb_u2g_coeff,
                                   c->yuv2rgb_v2g_coeff, c->yuv2rgb_y_offset >> 6));
    return 0;
}
