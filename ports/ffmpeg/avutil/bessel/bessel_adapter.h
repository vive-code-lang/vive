/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "bessel_vive.h"

double av_bessel_i0(double x)
{
    uint64_t result;
    av_assert0(vive_bessel_i0(av_double2int(x), &result));
    return av_int2double(result);
}
