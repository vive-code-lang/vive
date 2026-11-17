/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CABAC_BINARY_H
#define VIVE_H26X_CABAC_BINARY_H
#include "libavutil/avassert.h"
#include "libavcodec/defs.h"

#include <cabac_cursor.h>

#ifndef FF_VIVE_CABAC_INPUT
#define FF_VIVE_CABAC_INPUT ff_vive_cabac_input
#endif

static inline int ff_vive_decision(CABACContext *c, uint8_t *probability)
{
    FFCabacView input = FF_VIVE_CABAC_INPUT(c);
    uint64_t low, range, count, adapted, bin;
    av_assert0(vive_h26x_decision(input.data, input.size, (unsigned)c->low, c->range,
               *probability, input.end, ff_vive_cabac_read_mode(),
               &low, &range, &count, &adapted, &bin));
    *probability = adapted;
    ff_vive_cabac_advance(c, low, range, count);
    return bin;
}

typedef bool (*FFViveBypass)(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

static inline int ff_vive_bypass(CABACContext *c, int width, FFViveBypass worker)
{
    FFCabacView input = FF_VIVE_CABAC_INPUT(c);
    uint64_t low, count, value;
    av_assert0(worker(input.data, input.size, (unsigned)c->low, c->range, width, input.end,
                      ff_vive_cabac_read_mode(), &low, &count, &value));
    ff_vive_cabac_advance(c, low, c->range, count);
    return value;
}

static inline int ff_vive_terminate(CABACContext *c)
{
    FFCabacView input = FF_VIVE_CABAC_INPUT(c);
    uint64_t low, range, count, result;
    av_assert0(vive_h26x_terminate(input.data, input.size, (unsigned)c->low, c->range,
               c->bytestream - c->bytestream_start, input.end, ff_vive_cabac_read_mode(),
               &low, &range, &count, &result));
    ff_vive_cabac_advance(c, low, range, count);
    return result;
}

static inline int ff_vive_signed(CABACContext *c, int value)
{
    return ff_vive_bypass(c, value, vive_h26x_bypass_sign);
}

static inline const uint8_t *ff_vive_cabac_skip(CABACContext *c, int n)
{
    const uint8_t *base = c->bytestream_start;
    uint64_t from, restart;
    if (!vive_h26x_skip((unsigned)c->low, c->bytestream - base, c->bytestream_end - base,
                        (int64_t)n, &from, &restart))
        return NULL;
    if (ff_init_cabac_decoder(c, base + restart, c->bytestream_end - (base + restart)) < 0)
        return NULL;
    return base + from;
}
#endif
