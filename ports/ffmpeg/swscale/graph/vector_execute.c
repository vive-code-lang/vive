/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against an unmodified x86 FFmpeg source and its matching libraries.
 * Bind the exact kernel selected by its tables to both the original assembler
 * chain and the checked executor. This includes chains normally shortcut by
 * the whole-program packed shuffle. */
#include "config.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/refstruct.h"
#define backend_x86 test_assembly_backend
#include "libswscale/x86/ops.c"
#undef backend_x86
#define VIVE_GRAPH_VECTOR_IMPLEMENTATION
#include "graph_vector_execute.h"

SWS_DECL_FUNC(ff_sws_process4_x86);
void ff_sws_process4_x86_return(void);

static unsigned cases, tags[16];
static int cpu;
static unsigned last_tag, last_kind, last_flags;

static const SwsOpEntry *find_entry(SwsFuncPtr fn)
{
    for (int t = 0; t < FF_ARRAY_ELEMS(tables); t++)
        for (int j = 0; tables[t]->entries[j]; j++)
            if (tables[t]->entries[j]->func == fn) return tables[t]->entries[j];
    abort();
}

static uint32_t pixel(int type, int i)
{
    static const uint32_t ints[] = { 0, 1, 2, 3, 15, 127, 128, 254, 255, 256, 1023,
                                     32767, 32768, 65534, 65535, 65536, 0x7fffffff, 0x80000000, 0xffffffff };
    static const uint32_t fp[] = { 0, 0x80000000, 1, 0x3f000001, 0xbf800000, 0x3f800001,
        0x437f0000, 0x43800000, 0x46fffe00, 0x47000000, 0x477fff00, 0x47800000, 0x4effffff,
        0x4f000000, 0x7f800000, 0xff800000, 0x7fc01234, 0xffc01001, 0x7f801234 };
    return type == SWS_PIXEL_F32 ? fp[i % FF_ARRAY_ELEMS(fp)] : ints[i % FF_ARRAY_ELEMS(ints)];
}

static size_t advance(const SwsOp *op, int pixels)
{
    return (pixels * ff_sws_pixel_type_size(op->type) * (op->rw.packed ? op->rw.elems : 1)) >> op->rw.frac;
}

static void check(SwsOp *ops, int n)
{
    SwsOpList list = {.ops = ops, .num_ops = n};
    for (int k = 0; k < 4; k++) {
        list.order_src.in[k] = k;
        list.comps_src.flags[k] = ops[0].type == SWS_PIXEL_F32 ? 0 : SWS_COMP_EXACT;
    }
    ff_sws_op_list_update_comps(&list);
    const int pixels = 2 * FFMIN(get_mmsize(cpu), 32) / ff_sws_op_list_max_size(&list);
    SwsOpChain *chain = ff_sws_op_chain_alloc();
    ViveGraphVectorCode *code = vive_graph_vector_alloc(n, chain);
    if (!code || !chain) abort();
    code->pixels = pixels;
    SwsOp entries[SWS_MAX_OPS];
    memcpy(entries, ops, n * sizeof(*ops));
    SwsOpList rest = list;
    rest.ops = entries;
    for (int j = 0; j < n; j++) {
        SwsOp *e = rest.ops;
        int size = pixels;
        if (op_is_type_invariant(e)) {
            if (e->op == SWS_OP_CLEAR) normalize_clear(e);
            size *= ff_sws_pixel_type_size(e->type);
            e->type = SWS_PIXEL_U8;
        }
        int ret = ff_sws_op_compile_tables(tables, FF_ARRAY_ELEMS(tables), &rest, size, chain);
        if (ret == AVERROR(ENOTSUP)) {
            vive_graph_vector_free(code);
            return;
        }
        if (ret && ret != AVERROR(EAGAIN)) abort();
        vive_graph_vector_record(code, &ops[j], find_entry(chain->impl[j].cont), &chain->impl[j + 1].priv);
    }
    if (ff_sws_op_chain_append(chain, ff_sws_process4_x86_return, NULL, &(SwsOpPriv){0})) abort();
    enum { ROWS = 3, BLOCKS = 3, PITCH = 4096 };
    uint8_t src[4][ROWS][PITCH], actual[4][ROWS][PITCH], expected[4][ROWS][PITCH];
    const SwsOp *r = ff_sws_op_list_input(&list), *w = ops + n - 1;
    int source_kind = r ? r->type : SWS_PIXEL_U8;
    const int from = ff_sws_pixel_type_size(source_kind), width = advance(w, pixels) * BLOCKS;
    for (int plane = 0; plane < 4; plane++)
        for (int y = 0; y < ROWS; y++)
            for (int b = 0; b < PITCH; b += from) {
                uint32_t value = pixel(source_kind, 61 * plane + 97 * y + b / from);
                memcpy(&src[plane][y][b], &value, from);
            }
    memset(expected, 0xa5, sizeof(expected));
    memset(actual, 0xa5, sizeof(actual));
    SwsOpExec native = { .width = BLOCKS * pixels, .height = ROWS, .slice_h = ROWS }, checked;
    for (int p = 0; p < 4; p++) {
        int si = p & 1, di = !(p & 1);
        native.in[p] = src[p][si ? ROWS - 1 : 0] + 32;
        native.out[p] = expected[p][di ? ROWS - 1 : 0] + 32;
        native.in_stride[p] = si ? -PITCH : PITCH;
        native.out_stride[p] = di ? -PITCH : PITCH;
        native.in_bump[p] = native.in_stride[p] - (r ? advance(r, pixels) * BLOCKS : 0);
        native.out_bump[p] = native.out_stride[p] - width;
    }
    checked = native;
    for (int p = 0; p < 4; p++)
        checked.out[p] = actual[p][p & 1 ? 0 : ROWS - 1] + 32;
    ff_sws_process4_x86(&native, chain, 5, 11, 5 + BLOCKS, 11 + ROWS);
    vive_graph_vector_run(&checked, code, 5, 11, 5 + BLOCKS, 11 + ROWS);
    const int planes = w->rw.packed ? 1 : w->rw.elems;
    for (int p = 0; p < 4; p++)
        for (int y = 0; y < ROWS; y++)
            for (int i = 0; i < PITCH; i++) {
                /* A packed triple spills a discarded fourth dword. It may
                 * contain an undefined fourth register for 32-bit triples.
                 * The SSE bitpack also stores two unused bytes beyond width. */
                if (p < planes && i >= 32 + width && i < 36 + width &&
                    ((w->rw.elems == 3 && w->rw.packed && ff_sws_pixel_type_size(w->type) == 4) ||
                     (w->rw.frac == 3 && !(code->chain->cpu_flags & AV_CPU_FLAG_AVX2)))) continue;
                if (actual[p][y][i] != expected[p][y][i]) {
                    fprintf(stderr, "case %u cpu %x tag %u kind %u detail %u block %d plane %d row %d byte %d: %02x vs ASM %02x\n",
                            cases, cpu, last_tag, last_kind, last_flags, pixels, p, y, i, actual[p][y][i], expected[p][y][i]);
                    exit(2);
                }
            }
    for (int j = 0; j < n; j++) tags[ops[j].op]++;
    cases++;
    vive_graph_vector_free(code);
}

static SwsOp io(int tag, int kind, int elems, int packed, int frac)
{
    return (SwsOp){.op = tag, .type = kind, .rw = {.elems=elems, .packed=packed, .frac=frac}};
}

static void program(SwsOp middle, int to, int detail)
{
    last_tag = middle.op; last_kind = middle.type; last_flags = detail;
    for (int elems = 1; elems <= 4; elems++)
        for (int mode = 0; mode < 4; mode++) {
            /* Swizzles, field packing and dense matrices can read any channel. */
            int source = middle.op == SWS_OP_SWIZZLE || middle.op == SWS_OP_PACK ||
                         middle.op == SWS_OP_LINEAR ? 4 : elems;
            SwsOp ops[] = {io(SWS_OP_READ, middle.type, source, mode & 1, 0), middle,
                           io(SWS_OP_WRITE, to, elems, mode >> 1, 0)};
            check(ops, 3);
        }
}

static void catalog(void)
{
    for (int from = SWS_PIXEL_U8; from <= SWS_PIXEL_F32; from++) {
        for (int to = SWS_PIXEL_U8; to <= SWS_PIXEL_F32; to++)
            for (int expand = 0; expand <= 1; expand++)
                program((SwsOp){.op=SWS_OP_CONVERT,.type=from,.convert={.to=to,.expand=expand}},to,to | (expand << 8));
        program((SwsOp){.op=SWS_OP_SWAP_BYTES,.type=from},from,0);
        for (int selector=0; selector<3; selector++) {
            static const SwsSwizzleOp sw[] = {SWS_SWIZZLE(2,1,0,3),SWS_SWIZZLE(0,0,0,1),SWS_SWIZZLE(3,1,2,0)};
            program((SwsOp){.op=SWS_OP_SWIZZLE,.type=from,.swizzle=sw[selector]},from,selector);
        }
        for (int k = 0; k < 4; k++) {
            SwsOp clear = {.op=SWS_OP_CLEAR,.type=from};
            clear.c.q4[k] = (AVRational){k==0 ? -1 : 73, 1};
            program(clear,from,k);
        }
    }
    for (int shift = 0; shift <= 32; shift += 8)
        for (int tag=SWS_OP_LSHIFT;tag<=SWS_OP_RSHIFT;tag++)
            program((SwsOp){.op=tag,.type=SWS_PIXEL_U16,.c.u=shift},SWS_PIXEL_U16,shift);
    for (int i=0;i<2;i++) {
        int kind=i ? SWS_PIXEL_U16 : SWS_PIXEL_U8;
        program((SwsOp){.op=SWS_OP_SCALE,.type=kind,.c.q={i ? 65535 : 255,1}},kind,i);
    }
    for (int i=0;i<2;i++) {
        SwsOp op = {.op=i?SWS_OP_MAX:SWS_OP_MIN,.type=SWS_PIXEL_F32,.c.q4={{0,1},{-3,2},{3,2},{65535,1}}};
        program(op,SWS_PIXEL_F32,i);
    }
    program((SwsOp){.op=SWS_OP_SCALE,.type=SWS_PIXEL_F32,.c.q={-7,3}},SWS_PIXEL_F32,0);
    for (int log=0;log<=8;log++) {
        int side=1 << log;
        AVRational *d=av_refstruct_allocz(side*side*sizeof(*d));
        if (!d) abort();
        for(int i=0;i<side*side;i++) d[i]=(AVRational){i%251-20,256};
        SwsOp op={.op=SWS_OP_DITHER,.type=SWS_PIXEL_F32,.dither={.matrix=d,.size_log2=log,.y_offset={0,1,-1,2}}};
        program(op,SWS_PIXEL_F32,log);
        av_refstruct_unref(&d);
    }
    unsigned masks[] = {SWS_MASK_LUMA,SWS_MASK_ALPHA,SWS_MASK_LUMA|SWS_MASK_ALPHA,7,SWS_MASK_ROW(0),
        SWS_MASK_ROW(0)|SWS_MASK_ALPHA,SWS_MASK_DIAG3,SWS_MASK_DIAG4,SWS_MASK_DIAG3|SWS_MASK_OFF3,
        SWS_MASK_MAT3,SWS_MASK_MAT3|SWS_MASK_OFF3,SWS_MASK_MAT3|SWS_MASK_OFF3|SWS_MASK_ALPHA,
        SWS_MASK_MAT4,SWS_MASK_ALL};
    for (int i=0;i<FF_ARRAY_ELEMS(masks);i++) {
        SwsOp op={.op=SWS_OP_LINEAR,.type=SWS_PIXEL_F32,.lin.mask=masks[i]};
        for(int r=0;r<4;r++)
            for(int c=0;c<5;c++)
                op.lin.m[r][c] = (masks[i]&SWS_MASK(r,c)) ? (AVRational){(r+c)%2 ? -17 : 3, 7} :
                                                             (AVRational){r==c,1};
        program(op,SWS_PIXEL_F32,masks[i]);
    }
    struct { int type; SwsPackOp pattern; } fields[] = {
        {1,{{1,2,1,0}}},{1,{{3,3,2,0}}},{1,{{2,3,3,0}}},{2,{{5,6,5,0}}},
        {2,{{5,5,5,0}}},{2,{{4,4,4,0}}},{3,{{10,10,10,2}}},{3,{{2,10,10,10}}}};
    for(int i=0;i<FF_ARRAY_ELEMS(fields);i++)
        for (int tag=SWS_OP_UNPACK;tag<=SWS_OP_PACK;tag++)
            program((SwsOp){.op=tag,.type=fields[i].type,.pack=fields[i].pattern},fields[i].type,i);
    for (int f=1;f<=3;f+=2)
        for (int write=0;write<2;write++) {
            SwsOp ops[]={io(SWS_OP_READ,1,1,0,write?0:f),io(SWS_OP_WRITE,1,1,0,write?f:0)};
            last_tag=ops[write].op;last_kind=1;last_flags=f;check(ops,2);
        }
}

static void pipelines(void)
{
    unsigned old = cases;
    last_tag = SWS_OP_TYPE_NB;
    last_kind = SWS_PIXEL_F32;
    for (int n = 0; n < 4; n++) {
        last_flags = n;
        SwsOp transform = {.op=SWS_OP_LINEAR, .type=SWS_PIXEL_F32, .lin.mask=SWS_MASK_MAT3 | SWS_MASK_OFF3};
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 5; c++)
                transform.lin.m[r][c] = (transform.lin.mask & SWS_MASK(r,c)) ?
                    (AVRational){c == 4 ? -17 : 37 + 11*r + c, 16} : (AVRational){r == c,1};
        SwsOp ops[] = {
            io(SWS_OP_READ,SWS_PIXEL_U8,4,n&1,0),
            {.op=SWS_OP_CONVERT,.type=SWS_PIXEL_U8,.convert={SWS_PIXEL_F32}},
            transform,
            {.op=SWS_OP_MAX,.type=SWS_PIXEL_F32,.c.q4={{0,1},{0,1},{0,1},{0,1}}},
            {.op=SWS_OP_CONVERT,.type=SWS_PIXEL_F32,.convert={SWS_PIXEL_U16}},
            {.op=SWS_OP_RSHIFT,.type=SWS_PIXEL_U16,.c.u=2},
            {.op=SWS_OP_CONVERT,.type=SWS_PIXEL_U16,.convert={SWS_PIXEL_U8}},
            {.op=SWS_OP_SWIZZLE,.type=SWS_PIXEL_U8,.swizzle=SWS_SWIZZLE(2,1,0,3)},
            io(SWS_OP_WRITE,SWS_PIXEL_U8,3,n>>1,0),
        };
        check(ops, FF_ARRAY_ELEMS(ops));
    }
    SwsOp bit[] = {io(SWS_OP_READ,SWS_PIXEL_U8,1,0,3),
        {.op=SWS_OP_SCALE,.type=SWS_PIXEL_U8,.c.q={255,1}},
        {.op=SWS_OP_CONVERT,.type=SWS_PIXEL_U8,.convert={SWS_PIXEL_F32}},
        {.op=SWS_OP_SCALE,.type=SWS_PIXEL_F32,.c.q={7,8}},
        io(SWS_OP_WRITE,SWS_PIXEL_F32,1,0,0)};
    last_flags=4;check(bit,FF_ARRAY_ELEMS(bit));
    SwsOp clear[] = {
        {.op=SWS_OP_CLEAR,.type=SWS_PIXEL_U16,.c.q4={{32512,1},{0,0},{0,0},{0,0}}},
        {.op=SWS_OP_CLEAR,.type=SWS_PIXEL_U16,.c.q4={{0,0},{7,1},{4,1},{9,1}}},
        io(SWS_OP_WRITE,SWS_PIXEL_U16,4,1,0)};
    last_flags=5;check(clear,FF_ARRAY_ELEMS(clear));
    if ((cpu & AV_CPU_FLAG_AVX2) && cases - old < 5) {
        fprintf(stderr,"only %u multi-operation chains were admitted\n",cases-old);
        exit(4);
    }
}

int main(void)
{
    int native=av_get_cpu_flags();
    if (!(native & AV_CPU_FLAG_AVX2)) return 77;
    int modes[]={AV_CPU_FLAG_SSE4,native};
    for(int i=0;i<2;i++) { cpu=modes[i]; av_force_cpu_flags(cpu);catalog();pipelines(); }
    for(int op=SWS_OP_READ;op<SWS_OP_TYPE_NB;op++)
        if (!tags[op]) { fprintf(stderr,"no selected kernel for opcode %d\n",op);return 3; }
    printf("%u native chains matched for all fifteen operation families, SSE4 and native AVX2\n",cases);
    return 0;
}
