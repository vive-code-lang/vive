/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavcodec/vvc/cabac.c"

static unsigned random_word(unsigned *state)
{
    *state = *state * 1664525U + 1013904223U;
    return *state;
}

static void observation(const EntryPoint *ep, const uint8_t *source)
{
    printf(" cursor %td %d %d rice", ep->cc.bytestream - source, ep->cc.low, ep->cc.range);
    for (int j=0;j<FF_ARRAY_ELEMS(ep->stat_coeff);j++) printf(" %d",ep->stat_coeff[j]);
    putchar('\n');
    fwrite(ep->cabac_state, sizeof(ep->cabac_state), 1, stdout);
}

static int run(unsigned seed)
{
    uint8_t bits[4096 + AV_INPUT_BUFFER_PADDING_SIZE], maps[4][2][256];
    VVCLocalContext *lc=av_mallocz(sizeof(*lc));
    EntryPoint *ep=av_mallocz(sizeof(*ep));
    VVCFrameContext *fc=av_mallocz(sizeof(*fc));
    SliceContext sc={0};
    H266RawSliceHeader *sh=av_mallocz(sizeof(*sh));
    H266RawSPS *rs=av_mallocz(sizeof(*rs)); H266RawPPS *rp=av_mallocz(sizeof(*rp));
    VVCSPS s={.r=rs,.min_cb_log2_size_y=2,.ctb_log2_size_y=5};
    VVCPPS p={.r=rp,.width=64,.height=64,.min_cb_width=16,.ctb_width=2};
    CodingUnit cu={.x0=32,.y0=32};
    ALFParams alf[4]={0};
    unsigned rnd=seed;
    for (int i=0;i<sizeof(bits);i++) bits[i]=random_word(&rnd)>>24;
    bits[0]&=0x7f;
    for (int i=0;i<256;i++) for (int c=0;c<2;c++) {
        maps[0][c][i]=1U << (2 + (random_word(&rnd)%4));
        maps[1][c][i]=1U << (2 + (random_word(&rnd)%4));
        maps[2][c][i]=random_word(&rnd)%5;
        maps[3][c][i]=random_word(&rnd)%5;
    }
    for (int c=0;c<2;c++) {
        fc->tab.cb_height[c]=maps[0][c]; fc->tab.cb_width[c]=maps[1][c];
        fc->tab.cqt_depth[c]=maps[2][c]; fc->tab.cpm[c]=maps[3][c];
    }
    for (int i=0;i<4;i++) {
        for (int j=0;j<3;j++) alf[i].ctb_flag[j]=(random_word(&rnd)>>8)&1;
        for (int j=0;j<2;j++) alf[i].ctb_cc_idc[j]=(random_word(&rnd)>>12)%5;
    }
    p.ctb_to_col_bd=av_calloc(2,sizeof(*p.ctb_to_col_bd)); p.ctb_to_row_bd=av_calloc(2,sizeof(*p.ctb_to_row_bd));
    lc->fc=fc; lc->ep=ep; lc->sc=&sc; lc->cu=&cu; fc->ps.sps=&s; fc->ps.pps=&p; fc->tab.alf=alf; sc.sh.r=sh;
    s.bit_depth=8+2*(seed%3); rs->sps_persistent_rice_adaptation_enabled_flag=seed&1;
    sc.sh.slice_qp_y=(int)(seed%80)-8; sh->sh_slice_type=seed%3; sh->sh_cabac_init_flag=(seed>>1)&1;
    sh->sh_num_alf_aps_ids_luma=1+seed%8;
    rp->pps_chroma_qp_offset_list_len_minus1=seed%6;
    lc->ctb_left_flag=seed&1; lc->ctb_up_flag=(seed>>1)&1;
    sc.nb_eps=1+((seed>>2)&1); cu.bdpcm_flag[0]=(seed>>3)&1; cu.bdpcm_flag[1]=(seed>>4)&1;
    cu.isp_split_type=seed%3;
    if (ff_init_cabac_decoder(&ep->cc,bits,4096)<0) return 2;
    printf("start %u %d",seed,ff_vvc_cabac_init(lc,0,1,1)); observation(ep,bits);
    printf("degenerate %d",truncated_binary_decode(lc,-1));
    printf(" %d",fixed_length_decode(&ep->cc,-1));
    printf(" %d",ff_vvc_alf_ctb_filter_alt_idx(lc,1,0));
    printf(" %d\n",ff_vvc_alf_ctb_cc_idc(lc,1,1,0,0));
    for (int i=0;i<16;i++) {
        printf("bins %d",truncated_binary_decode(lc,(i*i+seed)%500));
        printf(" %d",fixed_length_decode(&ep->cc,i));
        printf(" %d",kth_order_egk_decode(&ep->cc,i%4,(seed+i)%20));
        printf(" %d",limited_kth_order_egk_decode(&ep->cc,i%3,2+i%6,3+i%7));
        printf(" %d",ff_vvc_sao_merge_flag_decode(lc));
        printf(" %d",ff_vvc_sao_type_idx_decode(lc));
        printf(" %d",ff_vvc_sao_band_position_decode(lc));
        printf(" %d",ff_vvc_sao_offset_abs_decode(lc));
        printf(" %d",ff_vvc_sao_offset_sign_decode(lc));
        printf(" %d",ff_vvc_sao_eo_class_decode(lc));
        printf(" %d",ff_vvc_alf_ctb_flag(lc,1,1,i%3));
        printf(" %d",ff_vvc_alf_use_aps_flag(lc));
        printf(" %d",ff_vvc_alf_luma_prev_filter_idx(lc));
        printf(" %d",ff_vvc_alf_luma_fixed_filter_idx(lc));
        printf(" %d",ff_vvc_alf_ctb_filter_alt_idx(lc,1+(i&1),1+i%8));
        printf(" %d",ff_vvc_alf_ctb_cc_idc(lc,1,1,i&1,1+i%4));
        printf(" %d",ff_vvc_tu_cb_coded_flag(lc));
        printf(" %d",ff_vvc_tu_cr_coded_flag(lc,i&1));
        printf(" %d",ff_vvc_tu_y_coded_flag(lc));
        printf(" %d",ff_vvc_cu_act_enabled_flag(lc));
        printf(" %d",ff_vvc_cu_qp_delta_abs(lc));
        printf(" %d",ff_vvc_cu_qp_delta_sign_flag(lc));
        printf(" %d",ff_vvc_cu_chroma_qp_offset_flag(lc));
        printf(" %d\n",ff_vvc_cu_chroma_qp_offset_idx(lc));
    }
    for (int m=0;m<32;m++) {
        VVCAllowedSplit a={.qt=m&1,.btv=(m>>1)&1,.bth=(m>>2)&1,.ttv=(m>>3)&1,.tth=(m>>4)&1};
        int pos=(m&1)?32:36, w=(m&2)?64:8, h=(m&4)?32:8;
        uint8_t left=99,top=77;
        get_left_top(lc,&left,&top,pos,pos,maps[0][m&1],maps[1][m&1]);
        printf("split %d %d %u %u",m,get_inc(lc,maps[2][m&1]),left,top);
        printf(" %d",ff_vvc_split_cu_flag(lc,pos,pos,w,h,m&1,&a));
        printf(" %d",ff_vvc_split_mode(lc,pos,pos,w,h,m%4,m%3,m&1,&a));
        printf(" %d\n",ff_vvc_non_inter_flag(lc,pos,pos,m&1));
    }
    observation(ep,bits);
    printf("unchanged %d",ff_vvc_cabac_init(lc,1,1,1)); observation(ep,bits);
    printf("tile %d",ff_vvc_cabac_init(lc,1,0,0)); observation(ep,bits);
    ep->cc.bytestream=bits+16; ep->cc.bytestream_end=bits+1; sc.nb_eps=1;
    printf("partial %d",ff_vvc_cabac_init(lc,1,0,0)); observation(ep,bits);
    av_free((void *)p.ctb_to_col_bd); av_free((void *)p.ctb_to_row_bd);
    av_free(sh); av_free(rs); av_free(rp); av_free(fc); av_free(ep); av_free(lc);
    return 0;
}

int main(void)
{
    for (unsigned seed=0;seed<96;seed++) if (run(seed)) return 1;
    return ferror(stdout)!=0;
}
