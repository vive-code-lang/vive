/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavutil/refstruct.h"
#include "libswscale/ops_internal.h"

/* Serialize logical fields. Dither-table allocations and chain pointers differ
 * by process. The optimizer can change the per-channel dither offsets. */
static void emit_op(const SwsOp *op)
{
    uint32_t image[68] = {op->op, op->type};
    switch (op->op) {
    case SWS_OP_READ: case SWS_OP_WRITE:
        image[2] = op->rw.elems; image[3] = op->rw.packed; image[4] = op->rw.frac; break;
    case SWS_OP_PACK: case SWS_OP_UNPACK:
        image[2] = AV_RL32(op->pack.pattern); break;
    case SWS_OP_SWIZZLE:
        image[2] = AV_RL32(op->swizzle.in); break;
    case SWS_OP_CLEAR: case SWS_OP_MIN: case SWS_OP_MAX:
        memcpy(image + 2, op->c.q4, sizeof(op->c.q4)); break;
    case SWS_OP_LINEAR:
        memcpy(image + 2, op->lin.m, sizeof(op->lin.m)); image[42] = op->lin.mask; break;
    case SWS_OP_DITHER:
        image[2] = op->dither.size_log2; image[3] = AV_RL32(op->dither.y_offset); break;
    case SWS_OP_CONVERT:
        image[2] = op->convert.to; image[3] = op->convert.expand; break;
    case SWS_OP_SCALE:
        image[2] = op->c.q.num; image[3] = op->c.q.den; break;
    case SWS_OP_RSHIFT: case SWS_OP_LSHIFT:
        image[2] = op->c.u; break;
    default: break;
    }
    memcpy(image + 44, op->comps.flags, sizeof(op->comps.flags));
    for (int i = 0; i < 4; i++) image[48] |= (uint32_t)op->comps.unused[i] << i;
    memcpy(image + 49, op->comps.min, sizeof(op->comps.min));
    memcpy(image + 57, op->comps.max, sizeof(op->comps.max));
    fwrite(image, sizeof(image), 1, stdout);
}

static SwsOp matrix(int pattern, int seed)
{
    SwsOp val = {.op = SWS_OP_LINEAR, .type = SWS_PIXEL_F32};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 5; j++) {
            AVRational q = {i == j, 1};
            if (pattern == 1 && j == i) q = (AVRational){3, 5};
            if (pattern == 2 && i == 0) q = (AVRational){j == 4 ? seed : 0, 1};
            if (pattern == 3 && (i == 0 || j == 0)) q = (AVRational){i == 0 && j == 2 ? 3 : 0, 1};
            if (pattern == 4) q = (AVRational){(i + 1) * (j + 3) - seed, 1 + (j % 3)};
            val.lin.m[i][j] = q;
        }
    val.lin.mask = ff_sws_linear_mask(val.lin);
    return val;
}

static void compare_case(int family, int seed)
{
    SwsOp ops[12] = {0};
    int n = 1;
    SwsPixelType type = family >= 6 && family <= 10 ? SWS_PIXEL_F32 : SWS_PIXEL_U16, output = type;
    ops[0] = (SwsOp){.op = SWS_OP_READ, .type = type, .rw = {.elems = 4, .packed = seed & 1}};
    if (family == 0) {
        ops[n++] = (SwsOp){.op = SWS_OP_SWAP_BYTES, .type = type};
        ops[n] = ops[n - 1];
        n++;
        for (int i = 0; i < 3; i++)
            ops[n++] = (SwsOp){.op = SWS_OP_LSHIFT, .type = type, .c.u = (seed + i) % 3};
    } else if (family == 1) {
        ops[n++] = (SwsOp){.op = SWS_OP_UNPACK, .type = type, .pack.pattern = {5, 6, 5, 0}};
        ops[n++] = (SwsOp){.op = SWS_OP_PACK, .type = type, .pack.pattern = {5, 6, 5, 0}};
    } else if (family == 2 || family == 3) {
        for (int j = 0; j < 3; j++) {
            SwsOp op = {.op = SWS_OP_CLEAR, .type = type};
            op.c.q4[(seed + j) & 3] = (AVRational){j, 1};
            ops[n++] = op;
        }
        ops[n++] = (SwsOp){.op = SWS_OP_SWIZZLE, .type = type,
                            .swizzle = family == 2 ? SWS_SWIZZLE(1,0,3,2) : SWS_SWIZZLE(0,0,0,3)};
        ops[n++] = (SwsOp){.op = SWS_OP_MIN, .type = type, .c.q4 = {{0,1},{3,1},{4,3},{17,1}}};
    } else if (family == 4 || family == 5) {
        ops[n++] = (SwsOp){.op = SWS_OP_SWIZZLE, .type = type, .swizzle = SWS_SWIZZLE(2,0,3,1)};
        ops[n++] = (SwsOp){.op = SWS_OP_SWIZZLE, .type = type,
                            .swizzle = family == 4 ? SWS_SWIZZLE(3,2,0,1) : SWS_SWIZZLE(1,1,2,3)};
    } else if (family >= 6 && family <= 10) {
        ops[n++] = matrix(family - 6, seed);
        if (seed & 1) ops[n++] = matrix((seed >> 1) % 5, seed + 7);
    } else if (family == 11) {
        ops[n++] = (SwsOp){.op = SWS_OP_CONVERT, .type = type, .convert.to = SWS_PIXEL_U32};
        output = SWS_PIXEL_U32;
        ops[n++] = (SwsOp){.op = SWS_OP_SCALE, .type = output,
                            .c.q = {seed & 1 ? 65537 : (1 << (seed % 4)), 1}};
        ops[n++] = (SwsOp){.op = SWS_OP_CONVERT, .type = output, .convert.to = SWS_PIXEL_U8};
        output = SWS_PIXEL_U8;
    } else {
        ops[n++] = (SwsOp){.op = SWS_OP_MAX, .type = type, .c.q4 = {{-9,1},{0,1},{2,3},{3,1}}};
        ops[n++] = (SwsOp){.op = SWS_OP_SCALE, .type = type, .c.q = {1,1 << (seed % 6)}};
    }
    ops[n++] = (SwsOp){.op = SWS_OP_WRITE, .type = output,
                         .rw = {.elems = 1 + (seed % 4), .packed = seed & 2}};
    SwsOpList input = {.ops = ops, .num_ops = n, .order_src = SWS_SWIZZLE(0,1,2,3),
                        .order_dst = SWS_SWIZZLE(0,1,2,3)};
    for (int i = 0; i < 4; i++) {
        input.comps_src.flags[i] = (seed & (1 << i) ? SWS_COMP_ZERO : 0) |
                                   (type == SWS_PIXEL_F32 ? 0 : SWS_COMP_EXACT);
        input.comps_src.min[i] = (AVRational){0, 1};
        input.comps_src.max[i] = (AVRational){seed & (1 << i) ? 0 : 127 + i, 1};
    }
    SwsOpList *program = ff_sws_op_list_duplicate(&input);
    if (!program) abort();
    int ret = ff_sws_op_list_optimize(program);
    int header[] = {500 + family, type, output, seed, ret, 12 + program->num_ops * (int)sizeof(uint32_t[68])};
    uint32_t maps[] = {AV_RL32(program->order_src.in), AV_RL32(program->order_dst.in), program->num_ops};
    fwrite(header, sizeof(header), 1, stdout);
    fwrite(maps, sizeof(maps), 1, stdout);
    for (int i = 0; i < program->num_ops; i++) emit_op(&program->ops[i]);
    ff_sws_op_list_free(&program);
}

int main(void)
{
    for (int family = 0; family < 13; family++)
        for (int seed = 0; seed < 16; seed++) compare_case(family, seed);
    fprintf(stderr, "208 optimized operation lists\n");
    return 0;
}
