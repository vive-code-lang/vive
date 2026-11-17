/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lfg.h>
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "overlap_view.h"

#define LFG_STATE(c) (uint8_t *)(c), sizeof(*(c))

void av_lfg_init(AVLFG *c, unsigned seed)
{
    uint8_t block[64];
    av_assert0(vive_lfg_seed(LFG_STATE(c), block, sizeof(block), seed, HAVE_BIGENDIAN));
}

int av_lfg_init_from_data(AVLFG *c, const uint8_t *data, unsigned length)
{
    /* Validate the upstream extent before borrowing caller storage. */
    if (length > UINT_MAX / 128U) return AVERROR(EINVAL);
    FFViveOverlapView input = ff_vive_overlap_view(data, length, c, sizeof(*c));
    av_assert0(vive_lfg_seed_bytes(input.prefix, input.before, input.suffix, input.after,
                                   LFG_STATE(c), input.middle, input.shared, HAVE_BIGENDIAN));
    return 0;
}

unsigned av_lfg_get(AVLFG *c)
{
    uint64_t sample;
    av_assert0(vive_lfg_draw(LFG_STATE(c), HAVE_BIGENDIAN, 0, &sample));
    return sample;
}

unsigned av_mlfg_get(AVLFG *c)
{
    uint64_t sample;
    av_assert0(vive_lfg_draw(LFG_STATE(c), HAVE_BIGENDIAN, 1, &sample));
    return sample;
}

void av_bmg_get(AVLFG *c, double out[2])
{
    uint64_t x, y;
    av_assert0(vive_lfg_gaussian(LFG_STATE(c), HAVE_BIGENDIAN, &x, &y));
    out[0] = av_int2double(x);
    out[1] = av_int2double(y);
}
#undef LFG_STATE
