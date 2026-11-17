/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Copyright (C) 2024 Niklas Haas */
#include <string.h>
#include <overlap_view.h>
#include <vive_sws_matrix.h>
#include "libavutil/avassert.h"

/* Two borrowed pointers may name the same matrix or a vector inside it.
 * Place their union in a single fixed-size frame so writes remain visible
 * to later reads through the other operand. Only the destination is copied back. */
static void swm_borrow(const SwsMatrix3x3 *matrix, const void *second, void *destination, int vector)
{
    uint8_t frame[2 * sizeof(SwsMatrix3x3)];
    FFViveBlockSpan spans[4] = {{(const uint8_t *)matrix, sizeof(*matrix), 0},
                               {(const uint8_t *)second, vector ? 3 * sizeof(float) : sizeof(*matrix), 0}};
    size_t len = ff_vive_place_block(spans);
    memcpy(frame + spans[0].at, spans[0].address, spans[0].size);
    memcpy(frame + spans[1].at, spans[1].address, spans[1].size);
    if (vector) {
        av_assert0(vive_swm_apply(frame, len, spans[0].at, spans[1].at, AV_HAVE_BIGENDIAN));
        memcpy(destination, frame + spans[1].at, spans[1].size);
    } else {
        av_assert0(vive_swm_mul(frame, len, spans[0].at, spans[1].at, AV_HAVE_BIGENDIAN));
        memcpy(destination, frame + spans[0].at, spans[0].size);
    }
}

void ff_sws_matrix3x3_mul(SwsMatrix3x3 *a, const SwsMatrix3x3 *b)
{ swm_borrow(a, b, a, 0); }

void ff_sws_matrix3x3_apply(const SwsMatrix3x3 *mat, float vec[3])
{ swm_borrow(mat, vec, vec, 1); }

void ff_sws_matrix3x3_invert(SwsMatrix3x3 *mat)
{ av_assert0(vive_swm_invert((uint8_t *)mat, sizeof(*mat), 0, AV_HAVE_BIGENDIAN)); }

static SwsMatrix3x3 swm_make(const AVColorPrimariesDesc *desc, AVWhitepointCoefficients target, int mode)
{
    const struct { AVColorPrimariesDesc desc; AVWhitepointCoefficients target; } input = {*desc, target};
    SwsMatrix3x3 frame[4];
    av_assert0(vive_swm_basis((const uint8_t *)&input, sizeof(input), (uint8_t *)frame, sizeof(frame),
                              mode, AV_HAVE_BIGENDIAN));
    return frame[0];
}

SwsMatrix3x3 ff_sws_rgb2xyz(const AVColorPrimariesDesc *desc)
{ return swm_make(desc, desc->wp, 0); }

SwsMatrix3x3 ff_sws_xyz2rgb(const AVColorPrimariesDesc *desc)
{ return swm_make(desc, desc->wp, 1); }

SwsMatrix3x3 ff_sws_get_adaptation(const AVPrimaryCoefficients *prim, AVWhitepointCoefficients from,
                                   AVWhitepointCoefficients to)
{ return swm_make(&(AVColorPrimariesDesc){.prim = *prim, .wp = from}, to, 2); }

SwsMatrix3x3 ff_sws_ipt_rgb2lms(const AVColorPrimariesDesc *desc)
{ return swm_make(desc, desc->wp, 3); }

SwsMatrix3x3 ff_sws_ipt_lms2rgb(const AVColorPrimariesDesc *desc)
{ return swm_make(desc, desc->wp, 4); }

bool ff_prim_superset(const AVPrimaryCoefficients *outer, const AVPrimaryCoefficients *inner)
{
    uint64_t yes;
    av_assert0(vive_swm_superset((const uint8_t *)outer, sizeof(*outer), (const uint8_t *)inner,
                                 sizeof(*inner), AV_HAVE_BIGENDIAN, &yes));
    return yes;
}
