/*
 * Copyright (c) 2012
 *      MIPS Technologies, Inc., California.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 * 3. Neither the name of the MIPS Technologies, Inc., nor the names of its
 *    contributors may be used to endorse or promote products derived from
 *    this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE MIPS TECHNOLOGIES, INC. ``AS IS'' AND
 * ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED.  IN NO EVENT SHALL THE MIPS TECHNOLOGIES, INC. BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS
 * OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
 * HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
 * LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
 * OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
 * SUCH DAMAGE.
 */
/* SPDX-License-Identifier: LGPL-2.1-or-later AND BSD-3-Clause */
#ifndef VIVE_CELP_MIPS_ADAPTER_H
#define VIVE_CELP_MIPS_ADAPTER_H

#include <stdbool.h>
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"
#include "overlap_view.h"

#define VIVE_CELP_MIPS_SPANS const uint8_t *, size_t, const uint8_t *, size_t, \
                             const uint8_t *, size_t, const uint8_t *, size_t, \
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t
bool vive_celp_mips_pole(VIVE_CELP_MIPS_SPANS, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_celp_mips_fir(VIVE_CELP_MIPS_SPANS, uint64_t, uint64_t, uint64_t);
#undef VIVE_CELP_MIPS_SPANS

static void vive_celp_mips_synthesis_filterf(float *out, const float *coeff, const float *in,
                                              int count, int order)
{
    size_t samples = FFMAX(0, count), taps = FFMAX(0, order);
    size_t history = FFMAX(4, (taps + 1) & ~(size_t)1);
    size_t ncoeff = samples >= 4 ? history : FFMAX(3, taps);
    uint8_t *dst = (uint8_t *)(out - history);
    size_t capacity = (history + samples) * sizeof(*out);
    FFViveOverlapView x = ff_vive_overlap_view((const uint8_t *)in, samples * sizeof(*in), dst, capacity);
    FFViveOverlapView a = ff_vive_overlap_view((const uint8_t *)coeff, ncoeff * sizeof(*coeff), dst, capacity);
    /* Clang sinks unneeded coefficient arithmetic into the four-output loop.
     * GCC also executes it for a scalar tail, setting observable FCSR flags. */
#if defined(__clang__) && defined(__OPTIMIZE__)
    const int eager_setup = 0;
#else
    const int eager_setup = 1;
#endif
    av_assert0(vive_celp_mips_pole(x.prefix, x.before, x.suffix, x.after,
                                   a.prefix, a.before, a.suffix, a.after, dst, capacity,
                                   x.middle, x.shared, a.middle, a.shared, samples, taps, history, HAVE_BIGENDIAN, eager_setup));
}

static void vive_celp_mips_zero_synthesis_filterf(float *out, const float *coeff, const float *in,
                                                   int count, int order)
{
    if (count <= 0)
        return;
    /* The assembly writes a complete last block and always reads a pair of taps. */
    size_t samples = ((size_t)count + 7) & ~(size_t)7;
    size_t taps = FFMAX(2, ((size_t)FFMAX(0, order) + 1) & ~(size_t)1);
    uint8_t *dst = (uint8_t *)out;
    size_t capacity = samples * sizeof(*out);
    FFViveOverlapView x = ff_vive_overlap_view((const uint8_t *)(in - taps),
                                               (samples + taps) * sizeof(*in), dst, capacity);
    FFViveOverlapView a = ff_vive_overlap_view((const uint8_t *)coeff, taps * sizeof(*coeff), dst, capacity);
    av_assert0(vive_celp_mips_fir(x.prefix, x.before, x.suffix, x.after,
                                  a.prefix, a.before, a.suffix, a.after, dst, capacity,
                                  x.middle, x.shared, a.middle, a.shared, samples, taps, HAVE_BIGENDIAN));
}
#endif
