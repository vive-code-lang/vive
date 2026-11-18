/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/log.h"
#include "libavutil/refstruct.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/vvc/dec.h"

__typeof__(ff_vvc_decode_frame_ps) stock_ff_vvc_decode_frame_ps;
__typeof__(ff_vvc_frame_ps_free) stock_ff_vvc_frame_ps_free;
__typeof__(ff_vvc_ps_uninit) stock_ff_vvc_ps_uninit;

typedef struct World {
    VVCContext decoder;
    VVCFrameContext frame;
    SliceContext sc, *slice;
} World;

static World stock, checked;
static H266RawSlice input;
static unsigned allocated, released;
static void count_drop(AVRefStructOpaque opaque, void *object) { released++; }
static void *new_object(size_t size)
{
    void *obj = av_refstruct_alloc_ext(size,0,NULL,count_drop);
    av_assert0(obj); allocated++;
    return obj;
}
static void world(World *w)
{
    memset(w,0,sizeof(*w));
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    av_assert0(c);
    w->decoder.avctx = c; c->priv_data = &w->decoder;
    w->decoder.gdr_recovery_point_poc = INV_POC;
    w->sc.ref = &input; w->slice = &w->sc;
    w->frame.slices = &w->slice; w->frame.nb_slices = 1;
}

static void raw_picture(void)
{
    H266RawSPS *s = input.sps = new_object(sizeof(*s));
    H266RawPPS *p = input.pps = new_object(sizeof(*p));
    input.ph = input.ph_ref = new_object(sizeof(*input.ph));
    s->sps_log2_ctu_size_minus5 = 0;
    p->pps_pic_width_in_luma_samples = 256;
    p->pps_pic_height_in_luma_samples = 192;
    p->num_tile_columns = p->num_tile_rows = p->num_tiles_in_pic = 1;
    p->col_width_val[0] = 8; p->row_height_val[0] = 6;
    p->pps_rect_slice_flag = p->pps_single_slice_per_subpic_flag = 1;
}

static void finish(World *w, int is_stock)
{
    void (*free_frame)(VVCFrameParamSets *) = is_stock ? stock_ff_vvc_frame_ps_free : ff_vvc_frame_ps_free;
    void (*free_bank)(VVCParamSets *) = is_stock ? stock_ff_vvc_ps_uninit : ff_vvc_ps_uninit;
    if (w->decoder.seq_decode & 1) {
        free_bank(&w->decoder.ps);
        if (w->frame.ps.pps) av_assert0(w->frame.ps.pps->r == input.pps);
        free_frame(&w->frame.ps);
    } else {
        free_frame(&w->frame.ps);
        free_bank(&w->decoder.ps);
    }
    av_assert0(!w->frame.ps.sps && !w->frame.ps.pps && !w->frame.ps.sl && !w->frame.ps.ph.rref);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(w->frame.ps.alf_list); i++) av_assert0(!w->frame.ps.alf_list[i]);
    w->decoder.avctx->priv_data = NULL;
    avcodec_free_context(&w->decoder.avctx);
}
static void free_picture(void)
{
    av_refstruct_unref(&input.sps);
    av_refstruct_unref(&input.pps);
    av_refstruct_unref(&input.ph_ref);
    input.ph = NULL;
}

static int missing_header(int is_stock)
{
    World *w = is_stock ? &stock : &checked;
    raw_picture(); input.ph = NULL; world(w);
    w->decoder.vcl_unit_type = VVC_GDR_NUT;
    w->decoder.last_eos = 1;
    int ret = (is_stock ? stock_ff_vvc_decode_frame_ps : ff_vvc_decode_frame_ps)(&w->frame,&w->decoder);
    printf("first GDR with missing PH: %s\n",ret == AVERROR_INVALIDDATA ? "invalid data" : "unexpected status");
    finish(w,is_stock); free_picture();
    return ret != AVERROR_INVALIDDATA || released != allocated;
}

static void weight_table(H266RawPredWeightTable *w, int seed)
{
    w->luma_log2_weight_denom = seed % 7;
    w->delta_chroma_log2_weight_denom = 1 - (int)(w->luma_log2_weight_denom > 1) * 2;
#define POPULATE(list) do {                                                      \
    w->num_weights_l##list = 1 + (seed + list*5) % 15;                            \
    for (int i = 0; i < w->num_weights_l##list; i++) {                           \
        w->luma_weight_l##list##_flag[i] = (seed+i+list) & 1;                     \
        w->chroma_weight_l##list##_flag[i] = (seed/3+i) & 1;                      \
        w->delta_luma_weight_l##list[i] = (i*5+seed)%25-12;                       \
        w->luma_offset_l##list[i] = (i*31+seed)%127-63;                          \
        for (int c = 0; c < 2; c++) {                                            \
            w->delta_chroma_weight_l##list[i][c] = (seed+i*3+c*7)%31-15;          \
            w->delta_chroma_offset_l##list[i][c] = (i*71+seed+c*341)%1023-511;    \
        }                                                                        \
    }                                                                            \
} while (0)
    POPULATE(0); POPULATE(1);
#undef POPULATE
}

static void source_parameters(int seed)
{
    H266RawSPS *s = input.sps;
    H266RawPPS *p = input.pps;
    H266RawPictureHeader *h = input.ph;
    s->sps_bitdepth_minus8 = 2 * (seed % 3);
    s->sps_affine_enabled_flag = seed & 1;
    s->sps_five_minus_max_num_subblock_merge_cand = seed % 5;
    s->sps_sbtmvp_enabled_flag = !!(seed & 2);
    h->ph_temporal_mvp_enabled_flag = !!(seed & 4);
    s->sps_log2_max_pic_order_cnt_lsb_minus4 = seed % 3;
    int range = 16 << s->sps_log2_max_pic_order_cnt_lsb_minus4;
    h->ph_pic_order_cnt_lsb = (seed * 13) % range;
    h->ph_poc_msb_cycle_present_flag = seed % 7 == 0;
    h->ph_poc_msb_cycle_val = 1 + seed % 11;
    h->ph_recovery_poc_cnt = seed % 5;
    p->pps_pic_width_in_luma_samples -= seed & 7;
    p->pps_pic_height_in_luma_samples -= (seed / 7) & 7;
    p->pps_wp_info_in_ph_flag = !!(seed & 2);
    weight_table(&h->ph_pred_weight_table,seed);
    h->ph_explicit_scaling_list_enabled_flag = !!(seed & 4);
    h->ph_scaling_list_aps_id = seed % VVC_MAX_SL_COUNT;
    h->ph_lmcs_enabled_flag = seed % 9 == 0;
    h->ph_lmcs_aps_id = seed % VVC_MAX_LMCS_COUNT;
    s->sps_virtual_boundaries_enabled_flag = seed % 9 != 8;
    s->sps_virtual_boundaries_present_flag = seed & 1;
    int x[] = {0,3,15}, y[] = {1,5,16};
    switch (seed % 9) {
    case 0: x[1] = 4; break;                    /* Exactly one CTB apart. */
    case 1: x[1] = 2; break;                    /* Writes the second point before refusing. */
    case 2: x[1] = 31; break;                   /* Width limit fails before the second write. */
    case 3: x[1] = 4; y[2] = 6; break;          /* X commits; Y fails spacing at its last point. */
    case 4: x[1] = 4; y[2] = 23; break;         /* Y fails its range. */
    case 5: x[1] = 4; y[2] = 22; break;         /* Last legal Y. */
    case 6: x[1] = 4; x[2] = 30; break;         /* Last legal X. */
    case 7: x[1] = 4; break;
    }
    s->sps_num_ver_virtual_boundaries = h->ph_num_ver_virtual_boundaries = 3;
    s->sps_num_hor_virtual_boundaries = h->ph_num_hor_virtual_boundaries = 3;
    for (int i = 0; i < 3; i++) {
        s->sps_virtual_boundary_pos_x_minus1[i] = s->sps_virtual_boundaries_present_flag ? x[i] : 20;
        s->sps_virtual_boundary_pos_y_minus1[i] = s->sps_virtual_boundaries_present_flag ? y[i] : 20;
        h->ph_virtual_boundary_pos_x_minus1[i] = !s->sps_virtual_boundaries_present_flag ? x[i] : 20;
        h->ph_virtual_boundary_pos_y_minus1[i] = !s->sps_virtual_boundaries_present_flag ? y[i] : 20;
    }
}

static void parameters(int seed)
{
    VVCALF *alf = new_object(sizeof(*alf));
    VVCScalingList *sl = new_object(sizeof(*sl));
    H266RawAPS *lmcs = new_object(sizeof(*lmcs));
    lmcs->lmcs_delta_max_bin_idx = seed % 3 == 0 ? 1 : 0;
    for (int k = 0; k < 2; k++) {
        World *w = k ? &checked : &stock;
        for (int i = 0; i < VVC_MAX_ALF_COUNT; i++)
            if ((i + seed) % 3) av_refstruct_replace(&w->decoder.ps.alf_list[i],alf);
        if ((seed % 5) != 2) av_refstruct_replace(&w->decoder.ps.scaling_list[input.ph->ph_scaling_list_aps_id],sl);
        if (seed % 3 != 1) av_refstruct_replace(&w->decoder.ps.lmcs_list[input.ph->ph_lmcs_aps_id],lmcs);
        w->frame.ps.ph.num_ver_vbs = w->frame.ps.ph.num_hor_vbs = 2;
        for (int i = 0; i < VVC_MAX_VBS; i++) {
            w->frame.ps.ph.vb_pos_x[i] = 0x7100 + i;
            w->frame.ps.ph.vb_pos_y[i] = 0x5200 + i;
        }
        memset(&w->frame.ps.ph.pwt,0x41,sizeof(w->frame.ps.ph.pwt));
    }
    av_refstruct_unref(&alf); av_refstruct_unref(&sl); av_refstruct_unref(&lmcs);
}

static int paired(int seed)
{
    int a = stock_ff_vvc_decode_frame_ps(&stock.frame,&stock.decoder);
    int b = ff_vvc_decode_frame_ps(&checked.frame,&checked.decoder);
    VVCFrameParamSets *s = &stock.frame.ps, *v = &checked.frame.ps;
    if (a != b || !s->sps != !v->sps || !s->pps != !v->pps ||
        (s->sps && (s->sps->r != v->sps->r || s->sps != stock.decoder.ps.sps_list[0] ||
                                                v->sps != checked.decoder.ps.sps_list[0])) ||
        (s->pps && (s->pps->r != v->pps->r || s->pps != stock.decoder.ps.pps_list[0] ||
                                                v->pps != checked.decoder.ps.pps_list[0])) ||
        memcmp(&s->ph,&v->ph,sizeof(s->ph)) || memcmp(&s->lmcs,&v->lmcs,sizeof(s->lmcs)) ||
        s->sl != v->sl || memcmp(s->alf_list,v->alf_list,sizeof(s->alf_list)) ||
        stock.decoder.ps.sps_id_used != checked.decoder.ps.sps_id_used ||
        stock.decoder.seq_decode != checked.decoder.seq_decode ||
        stock.decoder.no_output_before_recovery_flag != checked.decoder.no_output_before_recovery_flag ||
        stock.decoder.gdr_recovery_point_poc != checked.decoder.gdr_recovery_point_poc) {
        fprintf(stderr,"frame %d: status %d/%d, poc %d/%d, recovery %d/%d, vbs %d,%d/%d,%d\n",
                seed,a,b,s->ph.poc,v->ph.poc,stock.decoder.gdr_recovery_point_poc,
                checked.decoder.gdr_recovery_point_poc,s->ph.num_ver_vbs,s->ph.num_hor_vbs,
                v->ph.num_ver_vbs,v->ph.num_hor_vbs);
        abort();
    }
    return a;
}

static void configure_state(int kind, int previous, int prior, int eos, int recovery, int seq)
{
    for (int i = 0; i < 2; i++) {
        VVCContext *s = i ? &checked.decoder : &stock.decoder;
        s->vcl_unit_type = kind; s->poc_tid0 = previous;
        s->no_output_before_recovery_flag = prior; s->last_eos = eos;
        s->gdr_recovery_point_poc = recovery; s->seq_decode = seq;
    }
}

static void after_views(void)
{
    finish(&stock,1); finish(&checked,0); free_picture();
    av_assert0(allocated == released);
}
int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 2) return missing_header(!strcmp(argv[1],"--gdr-stock"));
    static const int kinds[] = {VVC_TRAIL_NUT,VVC_IDR_W_RADL,VVC_IDR_N_LP,VVC_CRA_NUT,VVC_GDR_NUT,VVC_RASL_NUT};
    int accepted = 0, rejected = 0, resumed = 0;
    for (int seed = 0; seed < 768; seed++) {
        raw_picture(); source_parameters(seed); world(&stock); world(&checked); parameters(seed);
        if (seed & 1) {
            input.header.sh_picture_header = *input.ph;
            av_refstruct_unref(&input.ph_ref);
            input.ph = &input.header.sh_picture_header;
        }
        int prev = (seed*19 % 199) - 99;
        configure_state(kinds[(seed/3)%6],prev,seed&1,!!(seed&2),seed%3 == 0 ? INV_POC : prev+1,seed&255);
        int ret = paired(seed);
        if (ret == 0) accepted++; else rejected++;
        H266RawPictureHeader *save_ph = input.ph;
        if (seed % 5 == 0) input.ph = NULL;
        if (seed % 13 == 0) {
            H266RawSPS *save_sps = input.sps; input.sps = NULL;
            av_assert0(paired(seed) == AVERROR_INVALIDDATA);
            input.sps = save_sps;
        } else if (seed % 7 == 0) {
            H266RawPPS *save_pps = input.pps; input.pps = NULL;
            av_assert0(paired(seed) == AVERROR_INVALIDDATA);
            input.pps = save_pps;
        } else {
            configure_state(VVC_GDR_NUT,prev,1,1,prev+2,255);
            paired(seed);
        }
        input.ph = save_ph; resumed++;
        after_views();
    }
    static const struct { int previous, low, cycle, clvss, expected; } order[] = {
        {8,0,0,0,16}, {0,8,0,0,8}, {-9,0,0,0,-16}, {-17,7,0,0,-9},
        {-1,0,0,0,0}, {-33,9,1,0,57}, {-33,9,0,1,9}, {-33,9,1,1,57}
    };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(order); i++) {
        raw_picture(); world(&stock); world(&checked);
        input.ph->ph_pic_order_cnt_lsb = order[i].low;
        input.ph->ph_poc_msb_cycle_present_flag = order[i].cycle;
        input.ph->ph_poc_msb_cycle_val = 3;
        configure_state(order[i].clvss ? VVC_IDR_N_LP : VVC_TRAIL_NUT,order[i].previous,0,0,INV_POC,0);
        av_assert0(paired(1000+i) == 0 && checked.frame.ps.ph.poc == order[i].expected);
        after_views();
    }
    static const struct { int width, minus, code; } limits[] = {
        {7, 2, 0}, {8, 2, 0}, {9, 0, 0}, {15, 1, AVERROR_INVALIDDATA},
        {16, 1, AVERROR_INVALIDDATA}, {17, 1, 0}, {248, 30, AVERROR_INVALIDDATA}, {249, 30, 0}
    };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(limits); i++) {
        raw_picture(); world(&stock); world(&checked);
        input.sps->sps_virtual_boundaries_enabled_flag = 1;
        input.pps->pps_pic_width_in_luma_samples = limits[i].width;
        input.pps->col_width_val[0] = (limits[i].width+31)/32;
        input.ph->ph_num_ver_virtual_boundaries = 1;
        input.ph->ph_virtual_boundary_pos_x_minus1[0] = limits[i].minus;
        av_assert0(paired(2000+i) == limits[i].code);
        after_views();
    }
    raw_picture(); world(&stock); world(&checked);
    input.sps->sps_log2_ctu_size_minus5 = 3;
    av_assert0(paired(3000) == AVERROR_PATCHWELCOME);
    after_views();
    av_assert0(missing_header(0) == 0);
    printf("%d accepted and %d rejected fresh pictures, %d repeated/missing-header transitions, %zu pinned POC and %zu boundary-limit cases matched; %u objects released\n",accepted,rejected,resumed,(size_t)FF_ARRAY_ELEMS(order),(size_t)FF_ARRAY_ELEMS(limits),released);
    return 0;
}
