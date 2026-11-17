/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/refstruct.h"
#include "libavutil/mem.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/cabac.h"

int stock_palette(VVCLocalContext *, VVCTreeType);
int checked_palette(VVCLocalContext *, VVCTreeType);

enum { GRID = 16, COEFFS = 3*32*32 + 10, LOG = 16384 };
typedef struct Query { int kind, a, b, c, response; } Query;
typedef struct Observation {
    Palette current[3], history[3];
    Query log[LOG];
    int coeff[COEFFS], used, count, status, units, tb[3][6], delta, offset;
    uint8_t tbw[2][GRID*GRID], tbh[2][GRID*GRID];
    int8_t qp[3][GRID*GRID], cu_qp[4];
} Observation;

static Observation *state;
static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS raw;
static H266RawPPS rpps;
static SliceContext sc;
static H266RawSliceHeader sh;
static CodingUnit cu;
static EntryPoint ep;
static unsigned random_state;
static int variant;

static unsigned next(void)
{
    random_state ^= random_state << 13;
    random_state ^= random_state >> 17;
    random_state ^= random_state << 5;
    return random_state;
}
static int response(int k, int a, int b, int c, int v)
{
    av_assert0(state->count < LOG);
    state->log[state->count++] = (Query){k,a,b,c,v};
    return v;
}
int tape_palette_predictor_run(VVCLocalContext *lc, int maximum)
{
    int v = variant % 17 == 3 ? AVERROR_INVALIDDATA : variant % 4 ? next() % (FFMIN(maximum,4)+1) : 0;
    return response(0,maximum,0,0,v);
}
int tape_num_signalled_palette_entries(VVCLocalContext *lc, int maximum)
{
    int v = variant % 23 == 1 ? AVERROR_INVALIDDATA : variant % 3 ? next() % (maximum+1) : 0;
    return response(1,maximum,0,0,v);
}
int tape_new_palette_entries(VVCLocalContext *lc, int depth)
{ return response(2,depth,0,0,next() & ((1<<depth)-1)); }
bool tape_palette_escape_val_present_flag(VVCLocalContext *lc)
{ return response(3,0,0,0,variant&1); }
bool tape_palette_transpose_flag(VVCLocalContext *lc)
{ return response(4,0,0,0,!!(variant&2)); }
bool tape_run_copy_flag(VVCLocalContext *lc, int prev_type, int prev_pos, int current)
{ return response(5,prev_type,prev_pos,current,(next()&3)==0); }
bool tape_copy_above_palette_indices_flag(VVCLocalContext *lc)
{ return response(6,0,0,0,next()&1); }
int tape_palette_idx_idc(VVCLocalContext *lc, int maximum, bool adjust)
{ return response(7,maximum,adjust,0,next()%(maximum-adjust+1)); }
int tape_palette_escape_val(VVCLocalContext *lc, int maximum)
{
    int v = variant % 11 == 0 ? AVERROR_INVALIDDATA : next() & maximum;
    return response(8,maximum,0,0,v);
}
int tape_cu_qp_delta_abs(VVCLocalContext *lc)
{ return response(9,0,0,0,variant % 19 == 0 ? 1000 : next()%8); }
int tape_cu_qp_delta_sign_flag(VVCLocalContext *lc)
{ return response(10,0,0,0,next()&1); }
int tape_cu_chroma_qp_offset_flag(VVCLocalContext *lc)
{ return response(11,0,0,0,next()&1); }
int tape_cu_chroma_qp_offset_idx(VVCLocalContext *lc)
{ return response(12,0,0,0,0); }

static void run(Observation *o, int test, int checked)
{
    const int format = test % 4, depth = 8 + 2*((test/3)%3);
    const int tree = !format ? SINGLE_TREE : (test/5)%3;
    memset(o,0,sizeof(*o));
    memset(&cu,0,sizeof(cu));
    memset(&ep,0,sizeof(ep));
    memset(&lc.parse,0,sizeof(lc.parse));
    memset(o->coeff,0xa7,sizeof(o->coeff));
    state = o; variant = test; random_state = (0x8157aU+test)*9371U;
    lc.fc=&fc; lc.sc=&sc; lc.ep=&ep; lc.cu=&cu; lc.coeffs=o->coeff;
    sc.sh.r=&sh; fc.ps.sps=&sps; fc.ps.pps=&pps; sps.r=&raw; pps.r=&rpps;
    memset(&sh,0,sizeof(sh)); memset(&raw,0,sizeof(raw)); memset(&rpps,0,sizeof(rpps));
    sc.sh.slice_qp_y = 6+(test%52); ep.qp_y = sc.sh.slice_qp_y; ep.is_first_qg=1;
    sh.sh_slice_type = test % 3; sh.sh_cu_chroma_qp_offset_enabled_flag = (test>>3)&1;
    rpps.pps_cu_qp_delta_enabled_flag = !!(test&4);
    rpps.pps_chroma_qp_offset_list_len_minus1 = test&1;
    sps.bit_depth=depth; sps.pixel_shift=depth>8; sps.qp_bd_offset=6*(depth-8); sps.log2_transform_range=15;
    sps.ctb_log2_size_y=5; sps.ctb_size_y=32; sps.min_cb_log2_size_y=2;
    raw.sps_chroma_format_idc=format; raw.sps_qtbtt_dual_tree_intra_flag=!!(test&2);
    raw.sps_joint_cbcr_enabled_flag=!!(test&1); raw.sps_min_qp_prime_ts=test%8;
    sps.hshift[1]=sps.hshift[2]=format==1||format==2; sps.vshift[1]=sps.vshift[2]=format==1;
    pps.min_cb_width=pps.min_tu_width=GRID;
    for (int c=0;c<3;c++) {
        for (int k=0;k<VVC_MAX_POINTS_IN_QP_TABLE;k++) sps.chroma_qp_table[c][k]=av_clip(k-3*c,0,63);
        for (int k=0;k<VVC_MAX_NUM_PALETTE_PREDICTOR_SIZE;k++) ep.pp[c].entries[k] = (k*71+c*101+test*3)&((1<<depth)-1);
        ep.pp[c].size = test%12==0 ? 63 : (test%11);
        cu.plt[c].size=12; memset(cu.plt[c].entries,0x5a,sizeof(cu.plt[c].entries));
        fc.tab.qp[c] = o->qp[c];
    }
    for (int c=0;c<2;c++) { fc.tab.tb_width[c]=o->tbw[c]; fc.tab.tb_height[c]=o->tbh[c]; }
    cu.tree_type=tree; cu.pred_mode=MODE_PLT; cu.x0=cu.y0=8;
    cu.cb_width=4<<(test%4); cu.cb_height=4<<((test/4)%4);
    fc.tu_pool=av_refstruct_pool_alloc(sizeof(TransformUnit),0);
    av_assert0(fc.tu_pool);
    if (test==384) av_max_alloc(1);
    o->status=(checked?checked_palette:stock_palette)(&lc,tree);
    if (test==384) av_max_alloc(SIZE_MAX);
    memcpy(o->current,cu.plt,sizeof(o->current)); memcpy(o->history,ep.pp,sizeof(o->history));
    memcpy(o->cu_qp,cu.qp,sizeof(o->cu_qp)); o->used=lc.coeffs-o->coeff;
    o->delta=lc.parse.is_cu_qp_delta_coded; o->offset=lc.parse.is_cu_chroma_qp_offset_coded;
    if (cu.tus.head) {
        TransformUnit *t=cu.tus.head; o->units=1;
        for (int i=0;i<t->nb_tbs;i++) {
            TransformBlock *b=&t->tbs[i];
            int values[6]={b->c_idx,b->tb_width,b->tb_height,b->qp,b->bd_shift,b->bd_offset};
            memcpy(o->tb[i],values,sizeof(values));
        }
        av_refstruct_unref(&cu.tus.head);
    }
    av_refstruct_pool_uninit(&fc.tu_pool);
}

int main(void)
{
    static Observation stock, checked;
    unsigned success=0, invalid=0, no_memory=0, queries=0, escapes=0;
    for (int test=0;test<=384;test++) {
        run(&stock,test,0); run(&checked,test,1);
        if (memcmp(&stock,&checked,sizeof(stock))) {
            fprintf(stderr,"palette case %d: status %d/%d, syntax events %d/%d, coeffs %d/%d\n",test,
                    stock.status,checked.status,stock.count,checked.count,stock.used,checked.used);
            return 1;
        }
        success+=stock.status==0; invalid+=stock.status==AVERROR_INVALIDDATA; no_memory+=stock.status==AVERROR(ENOMEM);
        queries+=stock.count;
        for (int j=0;j<stock.count;j++) escapes+=stock.log[j].kind==8;
    }
    printf("385 exact palette state and pixel-buffer pairs: %u successes, %u invalid, %u allocation refusal; "
           "%u CABAC query records, %u escapes\n",success,invalid,no_memory,queries,escapes);
    return 0;
}
