/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_arm32_reverse.h"
#include "planes.h"
#include "libavutil/avassert.h"

static int ff_vive_arm_rgba_nv12(SwsInternal *c, const uint8_t *const src[], const int ss[],
                                  int y, int h, uint8_t *const dst[], const int ds[])
{
    SwsArmPlanes image = {0};
    const int w = c->opts.src_w, pairs = AV_CEIL_RSHIFT(h, 1);
    const AVFrame *from = ff_vive_sws_frame(c, 0), *to = ff_vive_sws_frame(c, 1);
    image.src[0] = ff_vive_arm_plane(from, 0, src[0], ss[0], (ptrdiff_t)y * ss[0],
                                    h, (size_t)w * 4, pairs * 2, (size_t)w * 4);
    /* FFmpeg passes a pointer to the submitted slice and also applies y.
     * Prefer those actual bytes, then the supplied local row if the extra
     * displacement leaves even the backing allocation. */
    image.src[1] = ff_vive_arm_plane(from, 0, src[0], ss[0], 0,
                                    h, (size_t)w * 4, pairs * 2, (size_t)w * 4);
    image.dst[0] = ff_vive_arm_plane(to, 0, dst[0], ds[0], (ptrdiff_t)y * ds[0],
                                    c->opts.dst_h, w, pairs * 2, w);
    image.dst[1] = ff_vive_arm_plane(to, 1, dst[1], ds[1], (ptrdiff_t)(y / 2) * ds[1],
                                    AV_CEIL_RSHIFT(c->opts.dst_h, 1), FFALIGN(w, 2), pairs, w);
    const int32_t *m = c->input_rgb2yuv_table;
    uint8_t tile[2 * 16 * 4];
    av_assert0(vive_sws_arm_rgba_nv12((uintptr_t)&image, tile, sizeof(tile), w, h, y,
                                      !!(c->opts.flags & SWS_ACCURATE_RND),
                                      m[RY_IDX], m[GY_IDX], m[BY_IDX], m[RU_IDX], m[GU_IDX], m[BU_IDX],
                                      m[RV_IDX], m[GV_IDX], m[BV_IDX]));
    return 0;
}
