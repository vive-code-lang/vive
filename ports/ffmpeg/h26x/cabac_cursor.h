/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CABAC_CURSOR_H
#define VIVE_H26X_CABAC_CURSOR_H
#include <stddef.h>
#include <stdint.h>
#include "config.h"
#include "libavutil/macros.h"
#include "libavcodec/cabac.h"
#include "libavcodec/defs.h"

#ifndef UNCHECKED_BITSTREAM_READER
#define UNCHECKED_BITSTREAM_READER !CONFIG_SAFE_BITSTREAM_READER
#endif

/* The pinned native readers can keep a refill cursor at the nominal end
 * independently for ordinary context bins and bypass bins. A signed bypass,
 * termination and VVC's probability reader follow the translation unit. */
enum {
    FF_VIVE_CABAC_UNCHECKED = 1,
    FF_VIVE_CABAC_HOLD_DECISION = 2,
    FF_VIVE_CABAC_HOLD_BYPASS = 4,
};

static inline unsigned ff_vive_cabac_read_mode(void)
{
    if (!UNCHECKED_BITSTREAM_READER)
        return 0;
#if ARCH_AARCH64 && HAVE_INLINE_ASM
    return FF_VIVE_CABAC_UNCHECKED | FF_VIVE_CABAC_HOLD_DECISION;
#elif ARCH_X86 && HAVE_INLINE_ASM && (!defined(BROKEN_COMPILER) || !BROKEN_COMPILER)
    return FF_VIVE_CABAC_UNCHECKED | FF_VIVE_CABAC_HOLD_BYPASS;
#else
    return FF_VIVE_CABAC_UNCHECKED;
#endif
}

typedef struct FFCabacView {
    const uint8_t *data;
    size_t size, end;
} FFCabacView;

static inline FFCabacView ff_vive_cabac_input(const CABACContext *c)
{
    ptrdiff_t left = c->bytestream_end - c->bytestream;
    return (FFCabacView){ c->bytestream,
                          FFMAX(0, left + AV_INPUT_BUFFER_PADDING_SIZE), FFMAX(0, left) };
}

static inline void ff_vive_cabac_advance(CABACContext *c, uint64_t low, uint64_t range,
                                        size_t count)
{
    c->low = low;
    c->range = range;
    c->bytestream += count;
}

#endif
