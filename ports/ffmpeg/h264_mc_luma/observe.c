/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test-only interposition on both exported calls and their H.264 caller. */
#include "h264_mc_luma.h"
#include <stdio.h>
#include <stdlib.h>
ViveH264QpelFilter observe_filter;
ViveH264QpelWrite observe_write;
static _Thread_local uint8_t record[10];
static _Thread_local int pending;
static FILE *trace;

void qpel_reference(int plane, int list, int emulated, int field, int current, int long_ref)
{
    record[4] = plane;
    record[5] = list;
    record[6] = emulated;
    record[7] = field;
    record[8] = current;
    record[9] = long_ref;
}

bool vive_h264_qpel_filter(const uint8_t *src, size_t sn, uint8_t *pred, size_t pn,
                            uint8_t *sums, size_t wn, uint64_t stride, uint64_t depth,
                            uint64_t side, uint64_t x, uint64_t y, uint64_t big, uint64_t form, uint64_t *pixels)
{
    bool ok = observe_filter(src, sn, pred, pn, sums, wn, stride, depth, side, x, y, big, form, pixels);
    if (pending || !ok || *pixels != side * side)
        abort();
    pending = 1;
    record[0] = depth;
    record[1] = side;
    record[2] = x + 4*y;
    return ok;
}

bool vive_h264_qpel_write(const uint8_t *pred, size_t pn, uint8_t *dst, size_t dn,
                          uint64_t stride, uint64_t depth, uint64_t side, uint64_t avg, uint64_t big, uint64_t *pixels)
{
    bool ok = observe_write(pred, pn, dst, dn, stride, depth, side, avg, big, pixels);
    if (!pending || !ok || *pixels != side * side || record[0] != depth || record[1] != side)
        abort();
    pending = 0;
    record[3] = avg;
    if (!trace)
        trace = fopen(getenv("VIVE_H264_QPEL_TRACE"), "wb");
    if (!trace || fwrite(record, sizeof(record), 1, trace) != 1)
        abort();
    return ok;
}
