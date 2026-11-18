/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VVC_STOCK_CTU
void vvc_filter_syntax_test(VVCLocalContext *lc, int rx, int ry);

typedef struct Trace {
    unsigned count;
    struct { int bin, c, n, value; } seq[96];
    SAOParams sao[9];
    ALFParams alf[9];
    DBParams deblock[9];
} Trace;
static Trace *trace;
static uint32_t state;
static int bin(int id, int c, int n, int range)
{
    state ^= state << 13; state ^= state >> 17; state ^= state << 5;
    int value = state % range;
    av_assert0(trace->count < FF_ARRAY_ELEMS(trace->seq));
    trace->seq[trace->count++] = (__typeof__(trace->seq[0])){id, c, n, value};
    return value;
}
int sample_merge(VVCLocalContext *lc) { return bin(0,0,0,2); }
int sample_type(VVCLocalContext *lc) { return bin(1,0,0,3); }
int sample_abs(VVCLocalContext *lc) { return bin(2,0,0,32); }
int sample_sign(VVCLocalContext *lc) { return bin(3,0,0,2); }
int sample_band(VVCLocalContext *lc) { return bin(4,0,0,32); }
int sample_edge(VVCLocalContext *lc) { return bin(5,0,0,4); }
int sample_flag(VVCLocalContext *lc,int rx,int ry,int c) { return bin(6,c,ry*3+rx,2); }
int sample_aps(VVCLocalContext *lc) { return bin(7,0,0,2); }
int sample_prev(VVCLocalContext *lc) { return bin(8,0,0,4); }
int sample_fixed(VVCLocalContext *lc) { return bin(9,0,0,16); }
int sample_alt(VVCLocalContext *lc,int c,int n) { return bin(10,c,n,n); }
int sample_cc(VVCLocalContext *lc,int rx,int ry,int c,int n) { return bin(11,c,n,n+1); }

static void run(Trace *o, unsigned pattern, int checked)
{
    static VVCLocalContext lc;
    static VVCFrameContext fc;
    static VVCSPS sps;
    static VVCPPS pps;
    static H266RawSPS rsps;
    static SliceContext sc;
    static H266RawSliceHeader sh;
    static VVCALF filters[3];
    int rx=pattern%3, ry=(pattern/3)%3;
    trace=o; memset(o,0,sizeof(*o));
    for(int i=0;i<9;i++) {
        SAOParams *s=&o->sao[i];
        for(int c=0;c<3;c++) {
            s->type_idx[c]=(pattern+i+c)%3; s->eo_class[c]=(pattern+2*i+c)&3;
            s->band_position[c]=(7*pattern+i+c)&31;
            for(int k=0;k<4;k++) {
                s->offset_abs[c][k]=(pattern+i+k*c)&15; s->offset_sign[c][k]=(pattern+i+k+c)&1;
            }
            for(int k=0;k<5;k++) s->offset_val[c][k]=17*i+3*k-c;
        }
        memset(&o->alf[i],0x7b,sizeof(o->alf[i]));
        memset(&o->deblock[i],0x55,sizeof(o->deblock[i]));
    }
    lc.fc=&fc; lc.sc=&sc; fc.ps.sps=&sps; fc.ps.pps=&pps; sps.r=&rsps; sc.sh.r=&sh;
    pps.ctb_width=3; fc.tab.sao=o->sao; fc.tab.alf=o->alf; fc.tab.deblock=o->deblock;
    lc.ctb_left_flag=!!(pattern&1); lc.ctb_up_flag=!!(pattern&2);
    rsps.sps_chroma_format_idc=pattern%4; sps.bit_depth=8+2*(pattern%3);
    sh.sh_sao_luma_used_flag=!!(pattern&4); sh.sh_sao_chroma_used_flag=!!(pattern&8);
    sh.sh_alf_enabled_flag=!!(pattern&16); sh.sh_num_alf_aps_ids_luma=(pattern/7)%4;
    sh.sh_alf_cb_enabled_flag=!!(pattern&32); sh.sh_alf_cr_enabled_flag=!!(pattern&64);
    rsps.sps_ccalf_enabled_flag=!!(pattern&128);
    sh.sh_alf_cc_cb_enabled_flag=!!(pattern&256); sh.sh_alf_cc_cr_enabled_flag=!!(pattern&512);
    sh.sh_alf_aps_id_chroma=0; sh.sh_alf_cc_cb_aps_id=1; sh.sh_alf_cc_cr_aps_id=2;
    for(int i=0;i<3;i++) { fc.ps.alf_list[i]=&filters[i]; sc.sh.deblock.beta_offset[i]=i-2; sc.sh.deblock.tc_offset[i]=2-i; }
    filters[0].num_chroma_filters=1+(pattern%3);
    filters[1].num_cc_filters[0]=1+(pattern/3)%3; filters[2].num_cc_filters[1]=1+(pattern/7)%4;
    state=pattern*0x9e3779b9U+1;
    if(checked) vvc_filter_syntax_test(&lc,rx,ry);
    else { hls_sao(&lc,rx,ry); alf_params(&lc,rx,ry); deblock_params(&lc,rx,ry); }
}
int main(void)
{
    Trace original, actual;
    unsigned bins=0;
    for(unsigned i=0;i<12288;i++) {
        run(&original,i,0); run(&actual,i,1);
        if(memcmp(&original,&actual,sizeof(original))) {
            fprintf(stderr,"filter CTU %u consumed %u / %u bins\n",i,original.count,actual.count);
            return 1;
        }
        bins+=original.count;
    }
    printf("12288 complete SAO, ALF and deblock parameter records and %u CABAC bins matched\n",bins);
    return 0;
}
