/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"
#undef CHECK
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); exit(1); } } while (0)

static void number(uint32_t v) { fwrite(&v, sizeof(v), 1, stdout); }
static int rate_positions[2], rates;
static void positions(void *log, PutBitContext *pb, int n, const char *name, const int *subs, int64_t value)
{
    if (!strcmp(name, "bit_rate_value_minus1[sublayer_id][i]") && rates < 2)
        rate_positions[rates++] = put_bits_count(pb) - n;
}

static H266RawVPS *base(unsigned layers)
{
    H266RawVPS *v = av_mallocz(sizeof(*v)); CHECK(v);
    v->nal_unit_header.nal_unit_type = VVC_VPS_NUT;
    v->nal_unit_header.nuh_temporal_id_plus1 = 1;
    v->vps_video_parameter_set_id = 1;
    v->vps_max_layers_minus1 = layers - 1;
    v->vps_default_ptl_dpb_hrd_max_tid_flag = 1;
    v->vps_pt_present_flag[0] = 1;
    for (unsigned i=0; i<layers; i++) {
        v->vps_layer_id[i] = i;
        v->vps_independent_layer_flag[i] = 1;
    }
    return v;
}

static int encode(CodedBitstreamContext *ctx, H266RawVPS *vps, uint8_t *out, size_t size, int *n)
{
    PutBitContext pb;
    init_put_bits(&pb, out, size);
    int err = cbs_h266_write_vps(ctx, &pb, vps);
    *n = put_bits_count(&pb); flush_put_bits(&pb);
    return err;
}

static void schedules(CodedBitstreamContext *ctx)
{
    H266RawVPS *v = base(3);
    v->vps_timing_hrd_params_present_flag = 1;
    v->vps_num_ols_timing_hrd_params_minus1 = 1;
    v->vps_ols_timing_hrd_idx[1] = 1;
    v->vps_general_timing_hrd_parameters.time_scale = 1;
    v->vps_general_timing_hrd_parameters.general_nal_hrd_params_present_flag = 1;
    H266RawOlsTimingHrdParameters *o = &v->vps_ols_timing_hrd_parameters;
    o->fixed_pic_rate_general_flag[0] = o->fixed_pic_rate_within_cvs_flag[0] = 1;
    o->nal_sub_layer_hrd_parameters.bit_rate_value_minus1[0][0] = 1;
    uint8_t emitted[512 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, output[512] = {0};
    int bits, final;
    ctx->trace_enable = 1; ctx->trace_write_callback = positions;
    CHECK(!encode(ctx,v,emitted,512,&bits) && rates == 2);
    ctx->trace_enable = 0;
    /* Values 1 (010) and 2 (011) have the same Exp-Golomb width. Change
     * only the second schedule, independently of either parser. */
    int pos = rate_positions[1] + 2;
    emitted[pos / 8] ^= 1 << (7 - pos % 8);
    av_free(v);
    CodedBitstreamUnit u = {.type = VVC_VPS_NUT};
    CHECK(!ff_cbs_alloc_unit_content(ctx, &u));
    GetBitContext gb; init_get_bits(&gb, emitted, bits);
    CHECK(!cbs_h266_read_vps(ctx,&gb,u.content) && get_bits_count(&gb) == bits);
    H266RawVPS *r = u.content;
    int first = r->vps_ols_timing_hrd_parameters.nal_sub_layer_hrd_parameters.bit_rate_value_minus1[0][0];
    CHECK(!encode(ctx,r,output,sizeof(output),&final));
    int roundtrip = bits == final && !memcmp(emitted, output, (bits+7)/8);
#ifdef CHECKED_TIMING_ARRAY
    CHECK(first == 1 && r->additional_ols_timing && r->additional_ols_timing_ref);
    CHECK(r->additional_ols_timing[0].nal_sub_layer_hrd_parameters.bit_rate_value_minus1[0][0] == 2);
    CHECK(roundtrip);
    void *hold = av_refstruct_ref(u.content_ref);
    CHECK(!ff_cbs_make_unit_writable(ctx, &u));
    av_refstruct_unref(&hold);
    r = u.content;
    CHECK(r->additional_ols_timing[0].nal_sub_layer_hrd_parameters.bit_rate_value_minus1[0][0] == 2);
    CHECK(av_buffer_get_ref_count(r->additional_ols_timing_ref) == 1);
    CodedBitstreamUnit refused = {.type = VVC_VPS_NUT};
    CHECK(!ff_cbs_alloc_unit_content(ctx, &refused));
    init_get_bits(&gb,emitted,bits); av_max_alloc(1);
    int err = cbs_h266_read_vps(ctx, &gb, refused.content);
    av_max_alloc(INT_MAX);
    CHECK(err == AVERROR(ENOMEM) && !((H266RawVPS *)refused.content)->additional_ols_timing_ref);
    av_refstruct_unref(&refused.content_ref);
#else
    CHECK(first == 2 && !roundtrip);
#endif
    printf("first=%d input=1,2 bits=%d roundtrip=%d\n",first, bits,roundtrip);
    av_refstruct_unref(&u.content_ref);
}

static void layer_sets(CodedBitstreamContext *ctx)
{
    unsigned sizes[] = {2,3,6,15,32};
    for (unsigned k=0;k<FF_ARRAY_ELEMS(sizes);k++) for (int seed=0;seed<15;seed++) {
        unsigned layers=sizes[k];
        H266RawVPS *v=base(layers);
        v->vps_ols_mode_idc = seed % 4;
        v->vps_num_output_layer_sets_minus2 = 2;
        for (unsigned i=1;i<layers;i++) {
            int independent = v->vps_independent_layer_flag[i] = (i + seed) % 3 == 0;
            for (unsigned j=0;j<i && !independent;j++) {
                v->vps_direct_ref_layer_flag[i][j] = ((j*7+i*3+seed) % 5 == 0);
                v->vps_max_tid_il_ref_pics_plus1[i][j] = 1;
            }
        }
        for (int row=1;row<4;row++)
            for (unsigned j=0;j<layers;j++)
                v->vps_ols_output_layer_flag[row][j] = seed != 6 && ((j+row+seed) % 4 == 0);
        if (seed == 11) v->vps_layer_id[1] = v->vps_layer_id[0];
        uint8_t data[8192 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, output[8192] = {0}; int n, m;
        int e=encode(ctx,v,data,8192,&n);
        number(e); number(n); fwrite(data,1,(n+7)/8,stdout);
        if (!e) {
            for (int cut=0;cut<3;cut++) {
                CodedBitstreamUnit u={.type=VVC_VPS_NUT}; CHECK(!ff_cbs_alloc_unit_content(ctx,&u));
                GetBitContext gb; init_get_bits(&gb,data, cut==0 ? n : cut==1 ? n/2 : n-1);
                e=cbs_h266_read_vps(ctx,&gb,u.content); number(e); number(get_bits_count(&gb));
                H266RawVPS *r=u.content;
                number(r->vps_num_ptls_minus1); number(r->vps_num_dpb_params_minus1);
                if (!e) {
                    number(encode(ctx,r,output,sizeof(output),&m)); number(m); fwrite(output,1,(m+7)/8,stdout);
                }
                av_refstruct_unref(&u.content_ref);
            }
        }
        av_free(v);
    }
}

#ifdef CHECKED_GRAPH
static void closure(void)
{
    unsigned cases=0;
    for (unsigned graph=0;graph<(1u<<15);graph++) {
        unsigned reach[6], dependent=0, edge=0;
        for (unsigned i=0;i<6;i++) {
            reach[i]=1u<<i;
            for (unsigned j=0;j<i;j++,edge++) if (graph>>edge & 1) {
                dependent|=1u<<i; reach[i]|=reach[j];
            }
        }
        for (unsigned output=0;output<64;output++,cases++) {
            unsigned all=0;
            for (unsigned i=0;i<6;i++) if (output>>i & 1) all|=reach[i];
            uint64_t multi;
            CHECK(vive_vvps_multilayer(output,dependent,&multi));
            CHECK(multi == ((all & (all-1)) != 0));
        }
    }
    printf("%u graph/output-set comparisons against explicit dependency closure\n",cases);
}
#endif

int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    CodedBitstreamContext *ctx=NULL;
    CHECK(!ff_cbs_init(&ctx,AV_CODEC_ID_VVC,NULL));
    if (!strcmp(argv[1],"schedules")) schedules(ctx);
    if (!strcmp(argv[1],"sets")) layer_sets(ctx);
#ifdef CHECKED_GRAPH
    if (!strcmp(argv[1],"closure")) closure();
#endif
    ff_cbs_close(&ctx);
    return 0;
}
