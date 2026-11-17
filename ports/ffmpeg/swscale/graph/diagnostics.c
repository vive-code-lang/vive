/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"
#include "libswscale/ops.h"

/* Preserve every callback's level, fragment boundary and rendered bytes. */
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    char text[1024];
    int n = vsnprintf(text, sizeof(text), fmt, args);
    if (n < 0 || n >= sizeof(text)) abort();
    fwrite(&level, sizeof(level), 1, stdout);
    fwrite(&n, sizeof(n), 1, stdout);
    fwrite(text, 1, n, stdout);
}

static const AVRational q[] = {
    {0,0}, {-7,0}, {1,0}, {0,1}, {99,1}, {INT_MIN,1}, {1,-3}, {-11,9}, {1000,1000},
    {1001,17}, {-7,1001}, {1000000000,6}, {INT_MIN,1999}, {1,INT_MAX},
};

int main(void)
{
    SwsOp ops[SWS_OP_TYPE_NB + 1] = {0};
    SwsOpList list = {.ops=ops, .order_src=SWS_SWIZZLE(2,0,3,1), .order_dst=SWS_SWIZZLE(0,1,2,3)};
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture);
    ff_sws_op_list_print(NULL, AV_LOG_INFO, AV_LOG_TRACE, &list);
    list.num_ops = FF_ARRAY_ELEMS(ops);
    for (int i=0; i<list.num_ops; i++) {
        ops[i].op = i;
        ops[i].type = i % SWS_PIXEL_TYPE_NB;
        for (int k=0;k<4;k++) {
            ops[i].comps.flags[k] = (i + 3*k) & 15;
            ops[i].comps.unused[k] = (i + 5*k) % 4 == 2;
            if (i % 3) {
                ops[i].comps.min[k] = q[(i+k) % FF_ARRAY_ELEMS(q)];
                ops[i].comps.max[k] = q[(i+2*k+1) % FF_ARRAY_ELEMS(q)];
            }
        }
    }
    ops[SWS_OP_READ].rw = (SwsReadWriteOp){.elems=4,.frac=1};
    ops[SWS_OP_WRITE].rw = (SwsReadWriteOp){.elems=3,.frac=0,.packed=true};
    ops[SWS_OP_SWIZZLE].swizzle = (SwsSwizzleOp)SWS_SWIZZLE(2,3,1,0);
    ops[SWS_OP_PACK].pack = (SwsPackOp){{10,10,10,2}};
    ops[SWS_OP_UNPACK].pack = (SwsPackOp){{5,6,5,0}};
    ops[SWS_OP_LSHIFT].c.u = 123456789;
    ops[SWS_OP_RSHIFT].c.u = UINT_MAX;
    ops[SWS_OP_CONVERT].convert = (SwsConvertOp){SWS_PIXEL_F32,true};
    ops[SWS_OP_DITHER].dither = (SwsDitherOp){.size_log2=8,.y_offset={-1,0,1,127}};
    for(int i=0;i<4;i++) {
        ops[SWS_OP_CLEAR].c.q4[i] = q[i];
        ops[SWS_OP_MIN].c.q4[i] = q[i+4];
        ops[SWS_OP_MAX].c.q4[i] = q[i+8];
    }
    ops[SWS_OP_SCALE].c.q = q[10];
    for(int i=0;i<20;i++) ops[SWS_OP_LINEAR].lin.m[i/5][i%5]=q[i % FF_ARRAY_ELEMS(q)];
    ff_sws_op_list_print(NULL, AV_LOG_VERBOSE, AV_LOG_DEBUG, &list);
    SwsOpList matrix = {.ops=&ops[SWS_OP_LINEAR],.num_ops=1};
    uint32_t masks[] = {0,1,SWS_MASK_LUMA,SWS_MASK_ALPHA,SWS_MASK_LUMA|SWS_MASK_ALPHA,7,15,
        SWS_MASK_ROW(0),SWS_MASK_ROW(0)|SWS_MASK_ALPHA,SWS_MASK_COL(0),SWS_MASK_COL(0)|SWS_MASK_OFF3,
        SWS_MASK_OFF3,SWS_MASK_OFF3|SWS_MASK_ALPHA,SWS_MASK_DIAG3,SWS_MASK_DIAG4,
        SWS_MASK_DIAG3|SWS_MASK_ALPHA,SWS_MASK_DIAG3|SWS_MASK_OFF3,SWS_MASK_DIAG3|SWS_MASK_OFF3|SWS_MASK_ALPHA,
        SWS_MASK_DIAG4|SWS_MASK_OFF4,SWS_MASK_MAT3,SWS_MASK_MAT3|SWS_MASK_OFF3,
        SWS_MASK_MAT3|SWS_MASK_OFF3|SWS_MASK_ALPHA,SWS_MASK_MAT4,SWS_MASK_ALL};
    for(int i=0;i<FF_ARRAY_ELEMS(masks);i++) {
        matrix.ops[0].lin.mask=masks[i];
        ff_sws_op_list_print(NULL,AV_LOG_INFO,AV_LOG_TRACE,&matrix);
    }
    return ferror(stdout) != 0;
}
