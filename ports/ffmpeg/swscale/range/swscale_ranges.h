/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_range.h>
#include <swscale_range_dispatch.h>

static void sws_range_setup(SwsInternal *c)
{
    uint64_t lc, lo, cc, co;
    av_assert0(vive_sws_range_setup(c->dstBpc, c->opts.src_range, &lc, &lo, &cc, &co));
    c->lumConvertRange_coeff = lc;
    c->lumConvertRange_offset = lo;
    c->chrConvertRange_coeff = cc;
    c->chrConvertRange_offset = co;
}

void ff_vive_sws_range_row(void *dst, int width, int bytes, int group,
                           uint32_t coefficient, int64_t offset, bool expand,
                           enum ViveRangeArithmetic arithmetic)
{
    int samples = FFALIGN(width, group);
    av_assert0(vive_sws_range_plane(dst, (size_t)samples * bytes, samples, bytes,
                                   coefficient, offset, expand, AV_HAVE_BIGENDIAN, arithmetic));
}

static void sws_range_plane(void *dst, int width, int bytes,
                            uint32_t coefficient, int64_t offset, bool expand)
{
    ff_vive_sws_range_row(dst, width, bytes, 1, coefficient, offset, expand, VIVE_RANGE_PORTABLE);
}
