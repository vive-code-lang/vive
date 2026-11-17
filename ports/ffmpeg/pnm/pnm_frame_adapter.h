/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "pnm_adapter.h"

typedef struct FFViveNetpbmFrame {
    unsigned magic, width, height, channels, bits, yuv;
} FFViveNetpbmFrame;

typedef struct FFViveNetpbmRow {
    uint8_t *data[3];
    size_t bytes[3];
    uint64_t width, wire;
} FFViveNetpbmRow;

/* Byte views cover active samples only. AVFrame stores planar RGB as GBR. */
static bool ff_vive_netpbm_row(const FFViveNetpbmFrame *layout, const AVFrame *frame,
                               int writing, uint64_t ordinal, FFViveNetpbmRow *row)
{
    static const int rgb[] = { 2, 0, 1 };
    uint64_t first, y, planes, bytes;
    if (!vive_netpbm_row(layout->magic, layout->width, layout->height, layout->channels,
                         layout->bits, layout->yuv, writing, ordinal, &first, &y, &row->width,
                         &planes, &bytes, &row->wire))
        return false;
    for (int i = 0; i < 3; i++) {
        int plane = planes == 3 ? rgb[i] : first;
        row->data[i] = i < planes ? frame->data[plane] + (ptrdiff_t)y * frame->linesize[plane] : NULL;
        row->bytes[i] = i < planes ? bytes : 0;
    }
    return true;
}
