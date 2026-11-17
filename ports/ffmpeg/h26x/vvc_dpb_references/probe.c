/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/refstruct.h"
#include "libavcodec/cbs_h266.c"
#include "libavcodec/vvc/refs.h"

enum Scenario { NORMAL, WEIGHTED, SCALED, COLLOCATED, MISSING, EXHAUSTED, BAD_SLICE, CORRUPT,
                SHOW_CORRUPT, RECOVERY, INTER_LAYER, BAD_SCALE, WRAPPED_LSB, SELF_FULL, SCENARIOS };

static void ue(PutBitContext *pb, unsigned value)
{
    int n = av_log2(value + 1);
    if (n) put_bits(pb, n, 0);
    put_bits(pb, n + 1, value + 1);
}

/* Decode actual RPL structure and header wire syntax with two long-term POCs
 * separated by short-term entries. They occupy physical entries 1 and 3,
 * but both forms store their POC LSBs in long-term slots 0 and 1. */
static int syntax(CodedBitstreamContext *c, H266RawSPS *s, H266RawPPS *p, H266RefPicLists *r,
                  int header, int first, int second, int full_self)
{
    uint8_t bits[128 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    PutBitContext pb;
    GetBitContext gb;
    int n;
    p->pps_rpl1_idx_present_flag = 1;
    s->sps_log2_max_pic_order_cnt_lsb_minus4 = 6;
    s->sps_long_term_ref_pics_flag = 1;
    for (int lx = 0; lx < 2; lx++) {
        s->sps_num_ref_pic_lists[lx] = 1;
        init_put_bits(&pb, bits, 128);
        ue(&pb, 4); put_bits(&pb, 1, header);
        put_bits(&pb, 1, 1); ue(&pb, 0); put_bits(&pb, 1, 1);
        put_bits(&pb, 1, 0); if (!header) put_bits(&pb, 10, first);
        put_bits(&pb, 1, 1); ue(&pb, 1); put_bits(&pb, 1, 1);
        put_bits(&pb, 1, 0); if (!header) put_bits(&pb, 10, second);
        n = put_bits_count(&pb); flush_put_bits(&pb); init_get_bits(&gb, bits, n);
        if (cbs_h266_read_ref_pic_list_struct(c,&gb,&s->sps_ref_pic_list_struct[lx][0],lx,0,s) < 0 ||
            get_bits_count(&gb) != n) return 1;
    }
    init_put_bits(&pb, bits, 128);
    for (int lx = 0; lx < 2; lx++) {
        put_bits(&pb, 1, 1);
        if (header) put_bits(&pb, 10, first);
        put_bits(&pb, 1, full_self);
        if (full_self) ue(&pb, 0);
        if (header) put_bits(&pb, 10, second);
        put_bits(&pb, 1, 1); ue(&pb, 1);
    }
    n = put_bits_count(&pb); flush_put_bits(&pb); init_get_bits(&gb, bits, n);
    return cbs_h266_read_ref_pic_lists(c,&gb,s,p,r) < 0 || get_bits_count(&gb) != n;
}

static int fixture(CodedBitstreamContext *c, int header, int in_picture, int wide, enum Scenario mode, int frame)
{
    const int aliased = mode == WRAPPED_LSB || mode == SELF_FULL;
    const int first = aliased ? (1100 & 1023) : wide ? 517 : 5, second = wide ? 811 : 33;
    const int weighted = mode == WEIGHTED, pocs[] = {1100,1099,(aliased ? 0 : 1024) + first,1097 + weighted,second};
    const uint32_t addresses[] = {2,0,3};
    VVCContext *ctx = av_mallocz(sizeof(*ctx));
    VVCFrameContext *f = av_mallocz(sizeof(*f));
    SliceContext slice = { .slice_idx=1, .sh={.num_ctus_in_curr_slice=3,.ctb_addr_in_curr_slice=addresses} };
    H266RawSPS *s = av_mallocz(sizeof(*s)); H266RawPPS *p = av_mallocz(sizeof(*p));
    H266RawPictureHeader *ph = av_mallocz(sizeof(*ph)); H266RawSliceHeader *sh = av_mallocz(sizeof(*sh));
    VVCSPS sps = { .r=s, .max_pic_order_cnt_lsb=1024, .min_cb_size_y=8, .ctb_log2_size_y=5 };
    VVCPPS pps = { .r=p };
    RefPicListTab tabs[2] = {0}, *ctus[4] = {tabs,tabs,tabs,tabs};
    H266RefPicLists *r = in_picture ? &ph->ph_ref_pic_lists : &sh->sh_ref_pic_lists;
    ctx->avctx = avcodec_alloc_context3(NULL);
    ctx->gdr_recovery_point_poc = INV_POC;
    f->ps.sps=&sps; f->ps.pps=&pps; f->ps.ph.r=ph; f->ps.ph.poc=pocs[0];
    f->ref = &f->DPB[0]; f->ref->rpl=tabs; f->ref->rpl_tab=ctus; f->ref->nb_rpl_elems=2;
    slice.sh.r = sh;
    s->sps_weighted_pred_flag=weighted;
    s->sps_pic_width_max_in_luma_samples=s->sps_pic_height_max_in_luma_samples=64;
    p->pps_pic_width_in_luma_samples=p->pps_pic_height_in_luma_samples=64;
    p->pps_rpl_info_in_ph_flag=in_picture;
    ph->ph_temporal_mvp_enabled_flag=1; sh->sh_collocated_from_l0_flag=in_picture;
    if (syntax(c,s,p,r,header,first,second,mode==SELF_FULL)) return 1;
    for (int i=0; i<FF_ARRAY_ELEMS(f->DPB); i++) {
        VVCFrame *v=&f->DPB[i];
        v->frame=av_frame_alloc(); v->frame->buf[0]=av_buffer_alloc(1);
        v->sps=&sps; v->pps=&pps; v->flags=VVC_FRAME_FLAG_SHORT_REF|VVC_FRAME_FLAG_OUTPUT;
        v->poc=i<FF_ARRAY_ELEMS(pocs)?pocs[i]:100000+i;
        v->ref_width=v->ref_height=64;
    }
    VVCFrame *spare=&f->DPB[FF_ARRAY_ELEMS(f->DPB)-1];
    spare->sps=NULL; spare->pps=NULL; spare->flags=VVC_FRAME_FLAG_SHORT_REF;
    if (mode==SCALED || mode==COLLOCATED || mode==BAD_SCALE) {
        f->DPB[2].scaling_win.left_offset=1; f->DPB[2].ref_width= mode==BAD_SCALE ? 1024 : 48;
        if (mode==COLLOCATED) sh->sh_collocated_ref_idx=1;
    }
    if (mode==MISSING || mode==EXHAUSTED) f->DPB[2].poc=104000;
    if (mode==CORRUPT || mode==SHOW_CORRUPT || mode==RECOVERY) f->DPB[2].flags|=VVC_FRAME_FLAG_CORRUPT;
    if (mode==EXHAUSTED || mode==SHOW_CORRUPT || mode==SELF_FULL) ctx->avctx->flags|=AV_CODEC_FLAG_OUTPUT_CORRUPT;
    if (mode==RECOVERY) { ctx->vcl_unit_type=VVC_RASL_NUT; ctx->no_output_before_recovery_flag=1; }
    if (mode==BAD_SLICE) slice.slice_idx=2;
    if (mode==INTER_LAYER) r->rpl_ref_list[0].inter_layer_ref_pic_flag[2]=1;
    int ret = frame ? ff_vvc_frame_rpl(ctx,f,&slice) : ff_vvc_slice_rpl(ctx,f,&slice);
    printf("%d%d%d/%d/%d ret=%d ctb=%td%td%td%td collocated=%td spare=%d flags=",
           header,in_picture,wide,mode,frame,ret,ctus[0]-tabs,ctus[1]-tabs,ctus[2]-tabs,ctus[3]-tabs,
           f->ref->collocated_ref ? f->ref->collocated_ref-f->DPB : -1, !!spare->frame->buf[0]);
    for (int i=0;i<5;i++) printf("/%d",f->DPB[i].flags);
    for (int lx=0;lx<2;lx++) {
        RefPicList *list=&tabs[1].refPicList[lx];
        printf(" L%d[%d]",lx,list->nb_refs);
        for (int i=0;i<4;i++) {
            VVCRefPic *v=&list->refs[i];
            if (v->ref) printf(" %td:%d:%d:%d:%d/%d",v->ref-f->DPB,v->poc,v->is_lt,v->is_scaled,v->scale[0],v->scale[1]);
        }
    }
    putchar('\n');
    int expected = 0;
    switch (mode) {
    case SELF_FULL: case MISSING: case CORRUPT: case BAD_SLICE: case BAD_SCALE: case COLLOCATED: expected=AVERROR_INVALIDDATA; break;
    case EXHAUSTED: expected=AVERROR(ENOMEM); break;
    case INTER_LAYER: expected=AVERROR_PATCHWELCOME; break;
    default: break;
    }
    int bad = ret != expected;
    if (!ret) {
        for (int lx=0;lx<2;lx++) {
            RefPicList *l=&tabs[1].refPicList[lx]; bad |= l->nb_refs!=4;
            for (int i=0;i<4;i++) bad |= l->refs[i].ref != &f->DPB[i+1];
            bad |= l->refs[1].poc!=first || l->refs[3].poc!=second;
            if (mode==SCALED) bad |= l->refs[1].scale[0]!=12288 || l->refs[1].scale[1]!=16384;
        }
    }
    bad |= (!!spare->frame->buf[0])==frame;
    for (int i=0; i<FF_ARRAY_ELEMS(f->DPB); i++) av_frame_free(&f->DPB[i].frame);
    avcodec_free_context(&ctx->avctx);
    av_free(f); av_free(ctx); av_free(p); av_free(s); av_free(sh); av_free(ph);
    return bad;
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *c=NULL; int failed=0;
    if (ff_cbs_init(&c, AV_CODEC_ID_VVC, NULL)<0) return 2;
    CodedBitstreamH266Context *priv=c->priv_data;
    if (!priv->vps[0]) priv->vps[0]=av_refstruct_allocz(sizeof(H266RawVPS));
    av_log_set_level(AV_LOG_QUIET);
    int wide=argc>1 && !strcmp(argv[1],"wide");
    int alias=argc>1 && !strcmp(argv[1],"alias");
    for (int header=0;header<2;header++)
        for (int in_picture=0;in_picture<2;in_picture++)
            for (int mode=alias ? WRAPPED_LSB : 0;mode<(alias ? SCENARIOS : WRAPPED_LSB);mode++)
                for (int frame=0;frame<2;frame++)
                    failed+=fixture(c,header,in_picture,wide,mode,frame);
    ff_cbs_close(&c);
    if (failed) fprintf(stderr,"%d mismatched reference-list fixtures\n",failed);
    return !!failed;
}
