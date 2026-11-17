/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the same graph compiler FFmpeg uses for SWS_UNSTABLE, selecting a
 * backend explicitly so hardware dispatch cannot hide an untested case. */
#include "config.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/refstruct.h"
#include "libswscale/ops.h"
#include "libswscale/ops_internal.h"
#include "libswscale/ops_chain.h"

static int execute(SwsContext *ctx, const SwsOpBackend *b, SwsOp *ops, int n,
                   int variant, int required)
{
    SwsOpList list = { .ops = ops, .num_ops = n };
    SwsCompiledOp c = {0};
    for (int lane = 0; lane < 4; lane++) {
        list.order_src.in[lane] = lane;
        list.comps_src.flags[lane] = (lane == 2 ? SWS_COMP_ZERO : 0) |
                                     (ops[0].type == SWS_PIXEL_F32 ? 0 : SWS_COMP_EXACT);
        list.comps_src.min[lane] = (AVRational){0, 1};
        list.comps_src.max[lane] = (AVRational){lane == 2 ? 0 : 117 + lane, 1};
    }
    ff_sws_op_list_update_comps(&list);
    for (int i = 0; i < n; i++) {
        const SwsComps *facts = &ops[i].comps;
        int header[] = {400 + ops[i].op, ops[0].type, ops[n - 1].type, variant, i,
                        sizeof(facts->flags) + sizeof(facts->unused) + sizeof(facts->min) + sizeof(facts->max)};
        fwrite(header, sizeof(header), 1, stdout);
        fwrite(facts->flags, sizeof(facts->flags), 1, stdout);
        fwrite(facts->unused, sizeof(facts->unused), 1, stdout);
        fwrite(facts->min, sizeof(facts->min), 1, stdout);
        fwrite(facts->max, sizeof(facts->max), 1, stdout);
    }
    int ret = ff_sws_ops_compile_backend(ctx, b, &list, &c);
    enum { width = 64, height = 3, stride = width * 16 + 32 };
    int record[] = {ops[1].op, ops[0].type, ops[n - 1].type, variant, ret,
                    ret < 0 ? 0 : 4 * height * stride};
    fwrite(record, sizeof(record), 1, stdout);
    if (ret < 0) {
        if (required && strcmp(b->name, "x86")) {
            fprintf(stderr, "%s rejected op %d type %d variant %d: %d\n", b->name, ops[1].op, ops[0].type, variant, ret);
            exit(2);
        }
        return 0;
    }
    uint32_t in[4][height][stride / 4], out[4][height][stride / 4];
    SwsOpExec exec = { .width = width, .height = height, .slice_h = height };
    const SwsOp *read = ops, *write = ops + n - 1;
    int read_bits = 8 * ff_sws_pixel_type_size(read->type) * (read->rw.packed ? read->rw.elems : 1) >> read->rw.frac;
    int write_bits = 8 * ff_sws_pixel_type_size(write->type) * (write->rw.packed ? write->rw.elems : 1) >> write->rw.frac;
    memset(out, 0xd3, sizeof(out));
    for (int p = 0; p < 4; p++) {
        uint8_t *data = (uint8_t *)in[p];
        for (size_t i = 0; i < sizeof(in[p]); i++)
            data[i] = (i * 17 + (i >> 3) * 7 + p * 57 + variant) & 255;
        if (read->type == SWS_PIXEL_F32) {
            for (size_t i = 0; i < sizeof(in[p]) / 4; i++) {
                float value = ((int)((i * 53 + p * 37) % 997) - 387) / 19.0f;
                if (ops[1].op == SWS_OP_CONVERT) {
                    value = (i * 53 + p * 37) % 2041 / 8.0f;
                    if (write->type == SWS_PIXEL_U32 && i % 3 == 0)
                        value = (float)(UINT32_C(0xf0000000) + (uint32_t)i * 4096);
                }
                if (i % 31 == 0) value = -0.0f;
                memcpy(data + i * 4, &value, 4);
            }
        }
        exec.in[p] = data;
        exec.out[p] = (uint8_t *)out[p];
        exec.in_stride[p] = exec.out_stride[p] = stride;
        exec.in_bump[p] = stride - width * read_bits / 8;
        exec.out_bump[p] = stride - width * write_bits / 8;
    }
    exec.block_size_in = c.block_size * read_bits / 8;
    exec.block_size_out = c.block_size * write_bits / 8;
    c.func(&exec, c.priv, 0, 0, width / c.block_size, height);
    fwrite(out, sizeof(out), 1, stdout);
    if (c.free) c.free(c.priv);
    return 1;
}

static int program(SwsContext *ctx, const SwsOpBackend *b, SwsOpType kind, SwsPixelType type,
                   int variant, int required)
{
    SwsOp ops[] = {
        { .op = SWS_OP_READ, .type = type, .rw = { .elems = 4 } },
        { .op = kind, .type = type },
        { .op = SWS_OP_WRITE, .type = type, .rw = { .elems = 4 } },
    };
    SwsOp *op = &ops[1];
    switch (kind) {
    case SWS_OP_CLEAR:
        op->c.q4[3] = (AVRational){variant ? 0x7171 : 0, 1};
        break;
    case SWS_OP_MIN: case SWS_OP_MAX:
        for (int i = 0; i < 4; i++)
            op->c.q4[i] = (AVRational){(variant ? 31 : 128) + i * 7, 1};
        break;
    case SWS_OP_LSHIFT: case SWS_OP_RSHIFT:
        op->c.u = variant ? 7 : 2;
        break;
    case SWS_OP_SCALE:
        op->c.q = (AVRational){variant ? 3 : 11, 1};
        break;
    case SWS_OP_SWIZZLE:
        for (int i = 0; i < 4; i++) op->swizzle.in[i] = variant ? 0 : 3 - i;
        break;
    default: break;
    }
    return execute(ctx, b, ops, 3, variant, required);
}

static int layouts(SwsContext *ctx, const SwsOpBackend *b, SwsPixelType type)
{
    int count = 0;
    for (int elems = 1; elems <= 4; elems++) {
        for (int packed = 0; packed < 2; packed++) {
            SwsOp ops[] = {
                {.op = SWS_OP_READ, .type = type, .rw = {.elems = elems, .packed = packed && elems > 1}},
                {.op = SWS_OP_WRITE, .type = type, .rw = {.elems = elems, .packed = !packed && elems > 1}},
            };
            count += execute(ctx, b, ops, 2, 0, 1);
        }
    }
    if (type == SWS_PIXEL_U8) {
        for (int frac = 1; frac <= 3; frac += 2)
            for (int write = 0; write < 2; write++) {
                SwsOp ops[] = {
                    {.op = SWS_OP_READ, .type = type, .rw = {.elems = 1, .frac = write ? 0 : frac}},
                    {.op = SWS_OP_WRITE, .type = type, .rw = {.elems = 1, .frac = write ? frac : 0}},
                };
                count += execute(ctx, b, ops, 2, 0, 1);
            }
    }
    for (int to = SWS_PIXEL_U8; to <= SWS_PIXEL_U32; to++) {
        if (to == type) continue;
        for (int expand = 0; expand <= (type == SWS_PIXEL_U8); expand++) {
            SwsOp ops[] = {
                {.op = SWS_OP_READ, .type = type, .rw = {.elems = 4}},
                {.op = SWS_OP_CONVERT, .type = type, .convert = {.to = to, .expand = expand}},
                {.op = SWS_OP_WRITE, .type = to, .rw = {.elems = 4}},
            };
            count += execute(ctx, b, ops, 3, expand, 1);
        }
    }
    static const uint8_t widths[][4] = {
        {3,3,2,0}, {2,3,3,0}, {1,2,1,0}, {5,6,5,0},
        {5,5,5,0}, {4,4,4,0}, {2,10,10,10}, {10,10,10,2},
    };
    for (size_t i = 0; i < sizeof(widths) / sizeof(*widths); i++) {
        const uint8_t *w = widths[i];
        if (type != (i < 3 ? SWS_PIXEL_U8 : i < 6 ? SWS_PIXEL_U16 : SWS_PIXEL_U32)) continue;
        int elems = w[3] ? 4 : 3;
        for (int pack = 0; pack < 2; pack++) {
            SwsOp ops[] = {
                {.op = SWS_OP_READ, .type = type, .rw.elems = pack ? elems : 1},
                {.op = pack ? SWS_OP_PACK : SWS_OP_UNPACK, .type = type,
                 .pack.pattern = {w[0], w[1], w[2], w[3]}},
                {.op = SWS_OP_WRITE, .type = type, .rw.elems = pack ? 1 : elems},
            };
            count += execute(ctx, b, ops, 3, 0, 1);
        }
    }
    return count;
}

static int floating(SwsContext *ctx, const SwsOpBackend *b)
{
    int total = 0;
    for (int t = SWS_PIXEL_U8; t <= SWS_PIXEL_U32; t++)
        for (int from = 0; from < 2; from++) {
            SwsPixelType in = from ? SWS_PIXEL_F32 : t, out = from ? t : SWS_PIXEL_F32;
            SwsOp ops[] = {
                {.op = SWS_OP_READ, .type = in, .rw.elems = 4},
                {.op = SWS_OP_CONVERT, .type = in, .convert.to = out},
                {.op = SWS_OP_WRITE, .type = out, .rw.elems = 4},
            };
            total += execute(ctx, b, ops, 3, from, 1);
        }
    SwsOp ops[] = {
        {.op = SWS_OP_READ, .type = SWS_PIXEL_F32, .rw.elems = 4},
        {.type = SWS_PIXEL_F32},
        {.op = SWS_OP_WRITE, .type = SWS_PIXEL_F32, .rw.elems = 4},
    };
    for (int op = SWS_OP_MIN; op <= SWS_OP_SCALE; op++) {
        ops[1].op = op;
        for (int c = 0; c < 4; c++) ops[1].c.q4[c] = (AVRational){3 - c, 7 + c};
        total += execute(ctx, b, ops, 3, op, 1);
    }
    ops[1].op = SWS_OP_CLEAR;
    memset(&ops[1].c, 0, sizeof(ops[1].c));
    ops[1].c.q4[3] = (AVRational){7, 3};
    total += execute(ctx, b, ops, 3, 0, 1);
    const unsigned masks[] = {SWS_MASK_LUMA, SWS_MASK_ALPHA, SWS_MASK_DIAG3,
        SWS_MASK_MAT3 | SWS_MASK_OFF3, SWS_MASK_MAT4 | SWS_MASK_OFF4};
    for (size_t k = 0; k < sizeof(masks) / sizeof(*masks); k++) {
        ops[1].op = SWS_OP_LINEAR; ops[1].lin.mask = masks[k];
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 5; j++)
                ops[1].lin.m[i][j] = masks[k] & SWS_MASK(i, j) ?
                    (AVRational){i * 11 - j * 7 + 3, j * 5 + i + 3} : (AVRational){i == j, 1};
        total += execute(ctx, b, ops, 3, k, 1);
    }
    for (int log = 0; log <= 8; log++) {
        int side = 1 << log;
        AVRational *matrix = av_refstruct_allocz(side * side * sizeof(*matrix));
        if (!matrix) abort();
        for (int i = 0; i < side * side; i++)
            matrix[i] = log ? (AVRational){(i % 31) + 1, 33} : (AVRational){1, 2};
        ops[1] = (SwsOp){.op = SWS_OP_DITHER, .type = SWS_PIXEL_F32,
                         .dither = {.matrix = matrix, .size_log2 = log, .y_offset = {0, 1, -1, 3}}};
        total += execute(ctx, b, ops, 3, log, 1);
        av_refstruct_unref(&matrix);
    }
    return total;
}

static void shuffle_masks(void)
{
    const int lengths[] = {0, 3, 15, 16, 32, 65, 257};
    for (int type = SWS_PIXEL_U8; type <= SWS_PIXEL_U32; type++)
        for (int elems = 1; elems <= 4; elems++)
            for (int variant = 0; variant < 9; variant++)
                for (int s = 0; s < 7; s++) {
                    uint8_t data[265];
                    memset(data, 0xbe, sizeof(data));
                    int counts[2] = {0x71, 0x73};
                    SwsOp ops[] = {
                        {.op = SWS_OP_READ, .type = type, .rw = {.elems = elems, .packed = true}},
                        {.op = SWS_OP_SWIZZLE, .type = type, .swizzle.in = {2, 0, 1, 0}},
                        {.op = SWS_OP_SWAP_BYTES, .type = type},
                        {.op = SWS_OP_CLEAR, .type = type, .c.q4[1] = {0, 1}},
                        {.op = SWS_OP_WRITE, .type = type, .rw = {.elems = elems, .packed = true}},
                    };
                    SwsOpList list = {.ops = ops, .num_ops = 5};
                    uint8_t blank = 0x80;
                    switch (variant) {
                    case 1: ops[2].op = SWS_OP_CONVERT; ops[2].convert.expand = true; ops[4].type = SWS_PIXEL_U32; break;
                    case 2: ops[3].c.q4[1].num = 1; break;
                    case 3: blank = 0; break;
                    case 4: list.num_ops = 0; break;
                    case 5: list.num_ops--; break;
                    case 6: ops[0].rw.packed = false; break;
                    case 7: ops[4].rw.frac = 1; break;
                    case 8: ops[1].op = SWS_OP_CONVERT; ops[1].convert.expand = false; break;
                    }
                    int ret = ff_sws_solve_shuffle(&list, data + 3, lengths[s], blank, &counts[0], &counts[1]);
                    int header[] = {200, type, elems, variant, ret, sizeof(data) + sizeof(counts)};
                    fwrite(header, sizeof(header), 1, stdout);
                    fwrite(counts, sizeof(counts), 1, stdout);
                    fwrite(data, sizeof(data), 1, stdout);
                }
}

static void rational_transfers(void)
{
    const AVRational inputs[][4] = {
        {{13, 3}, {155, 7}, {7, 1}, {123456, 331}},
        {{0, 0}, {-9, 2}, {128, -7}, {1, 0}},
        {{3, 1}, {0, 1}, {65536, 1}, {-1, 1}},
    };
    for (int tag = SWS_OP_READ; tag <= SWS_OP_DITHER; tag++)
        for (int v = 0; v < 3; v++) {
            AVRational actual[4];
            memcpy(actual, inputs[v], sizeof(actual));
            SwsOp op = {.op = tag, .type = SWS_PIXEL_U16};
            switch (tag) {
            case SWS_OP_SWAP_BYTES: op.type = v == 0 ? SWS_PIXEL_U8 : v == 1 ? SWS_PIXEL_U16 : SWS_PIXEL_U32; break;
            case SWS_OP_SWIZZLE: op.swizzle = SWS_SWIZZLE(2,0,0,1); break;
            case SWS_OP_PACK: case SWS_OP_UNPACK: op.pack = (SwsPackOp){{5,6,5,0}}; break;
            case SWS_OP_LSHIFT: case SWS_OP_RSHIFT: op.c.u = 3; break;
            case SWS_OP_CONVERT: op.convert = (SwsConvertOp){.to = v == 0 ? SWS_PIXEL_F32 : SWS_PIXEL_U32,
                                                               .expand = v == 2}; break;
            case SWS_OP_CLEAR: case SWS_OP_MIN: case SWS_OP_MAX:
                memcpy(op.c.q4, inputs[(v + 1) % 3], sizeof(actual)); break;
            case SWS_OP_SCALE: op.c.q = (AVRational){-3, 5}; break;
            case SWS_OP_LINEAR:
                op.type = SWS_PIXEL_F32;
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 5; j++)
                        op.lin.m[i][j] = (AVRational){i * j - 1, i + j + 3};
                break;
            case SWS_OP_DITHER:
                op.type = SWS_PIXEL_F32;
                op.dither.y_offset[0] = -1; op.dither.y_offset[2] = 2;
                break;
            default: break;
            }
            ff_sws_apply_op_q(&op, actual);
            int header[] = {300 + tag, op.type, op.type, v, 0, sizeof(actual)};
            fwrite(header, sizeof(header), 1, stdout);
            fwrite(actual, sizeof(actual), 1, stdout);
        }
}

/* A dither matrix is independently owned by every entry in a list and by
 * its copies. The equivalent one-at-a-time stock removals avoid 8.1.1's
 * missing unref for the second element of a bulk removal. */
static void list_lifetime(void)
{
    SwsOpList *s = ff_sws_op_list_alloc();
    AVRational *matrix = av_refstruct_allocz(sizeof(*matrix));
    SwsOp io = {.op = SWS_OP_READ, .type = SWS_PIXEL_U8};
    if (!s || !matrix || ff_sws_op_list_append(s, &io) < 0) abort();
    for (int i = 0; i < 2; i++) {
        SwsOp op = {.op = SWS_OP_DITHER, .type = SWS_PIXEL_F32,
                    .dither.matrix = av_refstruct_ref(matrix)};
        if (ff_sws_op_list_append(s, &op) < 0) abort();
    }
    io.op = SWS_OP_WRITE;
    if (ff_sws_op_list_append(s, &io) < 0) abort();
    SwsOpList *copy = ff_sws_op_list_duplicate(s);
    if (!copy) abort();
#if CONFIG_LIBVIVE_SWSCALE_GRAPH
    ff_sws_op_list_remove_at(s, 0, 0);
    ff_sws_op_list_remove_at(s, 1, 2);
    SwsOp another = {.op = SWS_OP_DITHER, .type = SWS_PIXEL_F32,
                     .dither.matrix = av_refstruct_ref(matrix)};
    av_max_alloc(1);
    int rc = ff_sws_op_list_insert_at(s, 1, &another);
    av_max_alloc(INT_MAX);
    if (rc != AVERROR(ENOMEM)) abort();
#else
    ff_sws_op_list_remove_at(s, 1, 1);
    ff_sws_op_list_remove_at(s, 1, 1);
#endif
    if (s->num_ops != 2 || s->ops[0].op != SWS_OP_READ || s->ops[1].op != SWS_OP_WRITE ||
        av_refstruct_exclusive(matrix) || copy->num_ops != 4) abort();
    ff_sws_op_list_free(&copy);
    if (!av_refstruct_exclusive(matrix)) abort();
    av_refstruct_unref(&matrix);
    ff_sws_op_list_free(&s);
}

int main(void)
{
    list_lifetime();
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) return 1;
    int plans = 0;
    shuffle_masks();
    rational_transfers();
    const AVRational ratios[][4] = {
        {{-13, 3}, {255, -4}, {-2147483647, 5}, {1, 0}},
        {{19, 7}, {65535, 17}, {2147483647, -9}, {-1, -1}},
    };
    for (int t = SWS_PIXEL_U8; t <= SWS_PIXEL_F32; t++)
        for (int v = 0; v < 2; v++)
            for (int setup = 0; setup < 4; setup++) {
                SwsOp op = {.type = t};
                SwsOpPriv priv;
                memset(&priv, 0xa7, sizeof(priv));
                if (setup < 2) op.c.u = v ? 0xff772211u : 0x01020304u;
                else memcpy(op.c.q4, ratios[v], sizeof(op.c.q4));
                int ret = setup == 0 ? ff_sws_setup_u8(&op, &priv) : setup == 1 ? ff_sws_setup_u(&op, &priv) :
                          setup == 2 ? ff_sws_setup_q(&op, &priv) : ff_sws_setup_q4(&op, &priv);
                int record[] = {100 + setup, t, t, v, ret, sizeof(priv)};
                fwrite(record, sizeof(record), 1, stdout);
                fwrite(&priv, sizeof(priv), 1, stdout);
            }
    for (int k = 0; ff_sws_op_backends[k]; k++) {
        const SwsOpBackend *b = ff_sws_op_backends[k];
        int cpu = !strcmp(b->name, "c") || !strcmp(b->name, "x86");
        if (!cpu && strcmp(b->name, "memcpy")) continue;
        if (cpu) plans += floating(ctx, b);
        for (int t = SWS_PIXEL_U8; t <= SWS_PIXEL_U32; t++) {
            if (cpu) plans += layouts(ctx, b, t);
            for (int v = 0; v < 2; v++) {
                const SwsOpType all[] = {SWS_OP_CLEAR, SWS_OP_SWIZZLE, SWS_OP_MIN, SWS_OP_MAX,
                    SWS_OP_SCALE, SWS_OP_SWAP_BYTES, SWS_OP_LSHIFT, SWS_OP_RSHIFT};
                for (size_t i = 0; i < sizeof(all) / sizeof(*all); i++) {
                    int required = !strcmp(b->name, "memcpy") ?
                        ((all[i] == SWS_OP_CLEAR && !v) || (all[i] == SWS_OP_SWIZZLE && !v)) :
                        ((all[i] != SWS_OP_SWIZZLE || !v) && (all[i] != SWS_OP_CLEAR || !v) &&
                         (i < 5 || t != SWS_PIXEL_U8));
                    plans += program(ctx, b, all[i], t, v, required);
                }
            }
        }
    }
    fprintf(stderr, "%d compiled operation programs\n", plans);
    sws_free_context(&ctx);
    return plans ? 0 : 3;
}
