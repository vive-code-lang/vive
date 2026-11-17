/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"
#undef CHECK
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"line %d: %s\n",__LINE__,#x); exit(1); } } while (0)

static void num(uint32_t x) { fwrite(&x,sizeof(x),1,stdout); }
static void ue(PutBitContext *p, unsigned x)
{
    unsigned width = 0, n = x+1;
    while (n >>= 1) width++;
    put_bits(p,width,0);
    put_bits(p,width+1,x+1);
}
static void parameters(CodedBitstreamContext *ctx)
{
    CodedBitstreamH266Context *s = ctx->priv_data;
    s->vps[0] = av_refstruct_allocz(sizeof(*s->vps[0]));
    s->sps[0] = av_refstruct_allocz(sizeof(*s->sps[0]));
    s->pps[0] = av_refstruct_allocz(sizeof(*s->pps[0]));
    CHECK(s->vps[0] && s->sps[0] && s->pps[0]);
}
static void wide(CodedBitstreamContext *ctx, int fixed)
{
    CodedBitstreamH266Context *c = ctx->priv_data;
    c->sps[0]->sps_log2_max_pic_order_cnt_lsb_minus4 = 12;
    c->sps[0]->sps_poc_msb_cycle_flag = 1;
    c->sps[0]->sps_poc_msb_cycle_len_minus1 = 11;
    c->pps[0]->pps_picture_header_extension_present_flag = 1;
    uint8_t source[512+AV_INPUT_BUFFER_PADDING_SIZE] = {0}, output[512] = {0};
    PutBitContext p; init_put_bits(&p,source,512);
    put_bits(&p,1,1); put_bits(&p,1,0); put_bits(&p,1,1); put_bits(&p,1,0); ue(&p,0);
    put_bits(&p,16,0x1234); ue(&p,65536); put_bits(&p,1,1); put_bits(&p,12,0xa55);
    ue(&p,256);
    for (unsigned i=0;i<256;i++) put_bits(&p,8,i);
    int bits = put_bits_count(&p); flush_put_bits(&p);
    GetBitContext gb; init_get_bits(&gb,source,bits);
    H266RawPictureHeader ph={0};
    CHECK(cbs_h266_read_picture_header(ctx,&gb,&ph)==0);
    CHECK(ph.ph_recovery_poc_cnt == (fixed ? 65536 : 0));
    CHECK(ph.ph_poc_msb_cycle_val == (fixed ? 0xa55 : 0x55));
    CHECK(ph.ph_extension_length == (fixed ? 256 : 0));
    CHECK((get_bits_count(&gb) == bits) == fixed);
    init_put_bits(&p,output,sizeof(output));
    CHECK(!cbs_h266_write_picture_header(ctx,&p,&ph));
    int wrote=put_bits_count(&p); flush_put_bits(&p);
    int same = wrote == bits && !memcmp(source,output,(bits+7)/8);
    CHECK(same == fixed);
    printf("recovery=%u cycle=%u extension=%u cursor=%d/%d roundtrip=%d\n",
           ph.ph_recovery_poc_cnt,ph.ph_poc_msb_cycle_val,ph.ph_extension_length,
           get_bits_count(&gb),bits,same);
}

static void trace_field(const char *name,const int *subs,int64_t x) {
    fwrite(name,1,strlen(name)+1,stdout);num(x);
    num(subs?subs[0]:0);if(subs)for(int i=1;i<=subs[0];i++)num(subs[i]);
}
static void rd(void *log,GetBitContext *gb,int n,const char *name,const int *s,int64_t x)
{ num(get_bits_count(gb));num(n);trace_field(name,s,x); }
static void wr(void *log,PutBitContext *pb,int n,const char *name,const int *s,int64_t x)
{ num(put_bits_count(pb));num(n);trace_field(name,s,x); }

static void varied(CodedBitstreamContext *ctx)
{
    CodedBitstreamH266Context *c=ctx->priv_data;
    H266RawSPS *s=c->sps[0]; H266RawPPS *p=c->pps[0];
    ctx->trace_read_callback=rd;ctx->trace_write_callback=wr;
    for (int seed=0;seed<32;seed++) {
        int a=seed&1,b=(seed>>1)&1,d=(seed>>2)&1,e=(seed>>3)&1;
        s->sps_chroma_format_idc=seed%4;s->sps_log2_max_pic_order_cnt_lsb_minus4=4;
        s->sps_alf_enabled_flag=p->pps_alf_info_in_ph_flag=a;
        s->sps_ccalf_enabled_flag=b;s->sps_lmcs_enabled_flag=b;s->sps_explicit_scaling_list_enabled_flag=d;
        s->sps_virtual_boundaries_enabled_flag=e;p->pps_pic_width_in_luma_samples=32;p->pps_pic_height_in_luma_samples=8;
        s->sps_num_extra_ph_bytes=1;for(int i=0;i<8;i++)s->sps_extra_ph_bit_present_flag[i]=(i+seed)%3==0;
        s->sps_log2_ctu_size_minus5=1;s->sps_log2_min_luma_coding_block_size_minus2=0;
        s->sps_partition_constraints_override_enabled_flag=b;s->sps_qtbtt_dual_tree_intra_flag=d;
        s->sps_max_mtt_hierarchy_depth_intra_slice_chroma=a;
        p->pps_cu_qp_delta_enabled_flag=b;p->pps_cu_chroma_qp_offset_list_enabled_flag=d;
        s->sps_temporal_mvp_enabled_flag=d;s->sps_mmvd_fullpel_only_enabled_flag=a;
        s->sps_bdof_control_present_in_ph_flag=b;s->sps_dmvr_control_present_in_ph_flag=d;
        s->sps_prof_control_present_in_ph_flag=e;s->sps_affine_prof_enabled_flag=a;
        s->sps_bitdepth_minus8=2;p->pps_qp_delta_info_in_ph_flag=b;p->pps_init_qp_minus26=-3;
        s->sps_joint_cbcr_enabled_flag=e;s->sps_sao_enabled_flag=p->pps_sao_info_in_ph_flag=a;
        p->pps_dbf_info_in_ph_flag=b;p->pps_deblocking_filter_disabled_flag=d;
        p->pps_chroma_tool_offsets_present_flag=e;p->pps_picture_header_extension_present_flag=0;
        p->pps_output_flag_present_flag=e;
        uint8_t source[192+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        PutBitContext pb;init_put_bits(&pb,source,192);
        put_bits(&pb,1,a);put_bits(&pb,1,b);
        if(a)put_bits(&pb,1,0);
        put_bits(&pb,1,d);if(d)put_bits(&pb,1,e);
        ue(&pb,seed==31 ? 63 : 0);
        for(unsigned i=0;i<160;i++)put_bits(&pb,8,seed==0?0:(159*seed+17*i)&255);
        int end=put_bits_count(&pb);flush_put_bits(&pb);
        ctx->trace_enable=seed%7==1;
        for(int n=0;n<=end;n+=(n<100?5:153)) {
            H266RawPictureHeader ph={0};GetBitContext gb;init_get_bits(&gb,source,n);
            int result=cbs_h266_read_picture_header(ctx,&gb,&ph);
            num(result);num(get_bits_count(&gb));num(ph.ph_pic_parameter_set_id);num(ph.ph_pic_order_cnt_lsb);
            num(ph.ph_partition_constraints_override_flag);num(ph.ph_cu_qp_delta_subdiv_inter_slice);
            num(ph.ph_alf_enabled_flag);num(ph.ph_num_alf_aps_ids_luma);num(ph.ph_lmcs_enabled_flag);
            num(ph.ph_virtual_boundaries_present_flag);num(ph.ph_qp_delta);num(ph.ph_luma_beta_offset_div2);
            if (!result) {
                uint8_t out[512]={0};init_put_bits(&pb,out,sizeof(out));
                num(cbs_h266_write_picture_header(ctx,&pb,&ph));
                int bits=put_bits_count(&pb);num(bits);flush_put_bits(&pb);fwrite(out,1,(bits+7)/8,stdout);
            }
        }
    }
}
int main(int argc,char **argv)
{
    CodedBitstreamContext *ctx=NULL;av_log_set_level(AV_LOG_QUIET);
    CHECK(!ff_cbs_init(&ctx,AV_CODEC_ID_VVC,NULL));parameters(ctx);
    if(!strcmp(argv[1],"wide"))wide(ctx,argc>2&&atoi(argv[2]));
    if(!strcmp(argv[1],"fields"))varied(ctx);
    ff_cbs_close(&ctx);
    return 0;
}
