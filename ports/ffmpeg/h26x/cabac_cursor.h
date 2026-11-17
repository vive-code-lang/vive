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

/* FFmpeg's AArch64 decision reader keeps the cursor at end even when
 * bypass/termination and the independent VVC reader may consume padding. */
static inline unsigned ff_vive_cabac_read_mode(void)
{
#if ARCH_AARCH64 && HAVE_INLINE_ASM
    return UNCHECKED_BITSTREAM_READER ? 2 : 0;
#else
    return UNCHECKED_BITSTREAM_READER;
#endif
}

typedef struct FFCabacView {
    const uint8_t *data;
    size_t size, end;
} FFCabacView;

static inline FFCabacView ff_vive_cabac_input(const CABACContext *c)
{
    ptrdiff_t left = c->bytestream_end - c->bytestream;
    return (FFCabacView){ c->bytestream, left + AV_INPUT_BUFFER_PADDING_SIZE, FFMAX(0, left) };
}

static inline void ff_vive_cabac_advance(CABACContext *c, uint64_t low, uint64_t range,
                                        size_t count)
{
    c->low = low;
    c->range = range;
    c->bytestream += count;
}

#endif
