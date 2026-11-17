/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "overlap_view.h"
#include "vive_md5.h"

void av_md5_init(AVMD5 *ctx)
{
    av_assert0(vive_av_md5_init((uint8_t *)ctx, sizeof(*ctx), HAVE_BIGENDIAN));
}

void av_md5_update(AVMD5 *ctx, const uint8_t *src, size_t length)
{
    uint8_t *state = (uint8_t *)ctx;
    unsigned alignment = HAVE_FAST_UNALIGNED ? 4 : (uintptr_t)src & 3;
    FFViveOverlapView v = ff_vive_overlap_view(src, length, state, sizeof(*ctx));
    if (v.shared) {
        uint8_t block[64];
        av_assert0(vive_av_md5_update_overlap(state, sizeof(*ctx), v.prefix, v.before,
                   v.suffix, v.after, block, sizeof(block), v.middle, v.shared, HAVE_BIGENDIAN, alignment));
    } else {
        av_assert0(vive_av_md5_update(state, sizeof(*ctx), src, length, HAVE_BIGENDIAN, alignment));
    }
}

void av_md5_final(AVMD5 *ctx, uint8_t *dst)
{
    FFViveOverlapView v;
    av_assert0(vive_av_md5_finish((uint8_t *)ctx, sizeof(*ctx), HAVE_BIGENDIAN));
    v = ff_vive_overlap_view((uint8_t *)ctx->ABCD, sizeof(ctx->ABCD), dst, 16);
    av_assert0(vive_av_md5_digest(v.prefix, v.before, dst, 16, v.suffix, v.after,
                                  v.middle, v.shared, HAVE_BIGENDIAN));
}
