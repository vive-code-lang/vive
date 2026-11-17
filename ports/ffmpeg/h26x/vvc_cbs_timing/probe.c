/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"

#undef CHECK
#if defined(CONFIG_LIBVIVE_VVC_CBS_TIMING) && CONFIG_LIBVIVE_VVC_CBS_TIMING
static int probe_read_vui(CodedBitstreamContext *ctx, GetBitContext *rw, H266RawVUI *o, int chroma)
{ VVT_ENTRY(vui, (uintptr_t)o, chroma); }
static int probe_write_vui(CodedBitstreamContext *ctx, PutBitContext *rw, H266RawVUI *o, int chroma)
{ VVT_ENTRY(vui, (uintptr_t)o, chroma); }
static int probe_read_extension(CodedBitstreamContext *ctx, GetBitContext *rw, H266RawExtensionData *o,
                                uint32_t bytes, int pos)
{ VVT_ENTRY(payload_extension, (uintptr_t)o, bytes, pos); }
#else
#define probe_read_vui cbs_h266_read_vui_parameters
#define probe_write_vui cbs_h266_write_vui_parameters
#define probe_read_extension cbs_h266_read_payload_extension
#endif

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"line %d: %s\n", __LINE__, #x); exit(1); } } while (0)
static void emit(uint32_t value) { fwrite(&value, sizeof(value), 1, stdout); }
static void ue(PutBitContext *p, unsigned value)
{
    unsigned bits = 0, n = value + 1;
    while (n >>= 1) bits++;
    put_bits(p, bits, 0);
    put_bits64(p, bits + 1, value + 1);
}

/* The two CPB schedules have independent bit_rate, cpb_size and cbr
 * values. Build the bitstream directly from their syntax elements. */
static void schedules(CodedBitstreamContext *ctx, int fixed)
{
    H266RawGeneralTimingHrdParameters general = {
        .general_nal_hrd_params_present_flag = 1, .general_vcl_hrd_params_present_flag = 1
    };
    uint8_t original[64 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, encoded[64] = {0};
    PutBitContext p;
    init_put_bits(&p, original, 64);
    put_bits(&p, 1, 1); ue(&p, 0);
    ue(&p, 1); ue(&p, 3); put_bits(&p, 1, 0);
    ue(&p, 9); ue(&p, 11); put_bits(&p, 1, 1);
    int size = put_bits_count(&p); flush_put_bits(&p);
    H266RawOlsTimingHrdParameters ols = {0};
    GetBitContext gb; init_get_bits(&gb, original, size);
    CHECK(!cbs_h266_read_ols_timing_hrd_parameters(ctx, &gb, &ols, 0, 0, &general));
    CHECK(get_bits_count(&gb) == size);
    H266RawSubLayerHRDParameters *nal = &ols.nal_sub_layer_hrd_parameters;
    H266RawSubLayerHRDParameters *vcl = &ols.vcl_sub_layer_hrd_parameters;
    CHECK(nal->bit_rate_value_minus1[0][0] == (fixed ? 1 : 9));
    CHECK(vcl->bit_rate_value_minus1[0][0] == (fixed ? 9 : 0));
    CHECK(nal->cpb_size_value_minus1[0][0] == (fixed ? 3 : 11));
    CHECK(vcl->cbr_flag[0][0] == fixed);
    init_put_bits(&p, encoded, sizeof(encoded));
    CHECK(!cbs_h266_write_ols_timing_hrd_parameters(ctx, &p, &ols, 0, 0, &general));
    int wrote = put_bits_count(&p); flush_put_bits(&p);
    CHECK((wrote == size && !memcmp(original, encoded, (size + 7)/8)) == fixed);
    printf("NAL=%u VCL=%u input=%d output=%d roundtrip=%d\n", nal->bit_rate_value_minus1[0][0],
           vcl->bit_rate_value_minus1[0][0], size, wrote, fixed);
}

static void latency(CodedBitstreamContext *ctx, int fixed)
{
    const uint32_t values[] = {256, 65539, UINT32_MAX - 1};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); i++) {
        uint8_t wire[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, out[32] = {0};
        PutBitContext p;
        init_put_bits(&p, wire, 32);
        ue(&p, 15); ue(&p, 14); ue(&p, values[i]);
        const int size = put_bits_count(&p);
        flush_put_bits(&p);
        H266DpbParameters dpb = {0};
        GetBitContext gb;
        init_get_bits(&gb, wire, size);
        CHECK(!cbs_h266_read_dpb_parameters(ctx, &gb, &dpb, 2, 0));
        CHECK(get_bits_count(&gb) == size);
        CHECK(dpb.dpb_max_latency_increase_plus1[2] == (fixed ? values[i] : (uint8_t)values[i]));
        CHECK(dpb.dpb_max_latency_increase_plus1[1] == 0);
        init_put_bits(&p, out, sizeof(out));
        CHECK(!cbs_h266_write_dpb_parameters(ctx, &p, &dpb, 2, 0));
        const int wrote = put_bits_count(&p);
        flush_put_bits(&p);
        const int exact = wrote == size && !memcmp(wire, out, (size + 7) / 8);
        CHECK(exact == fixed);
        printf("latency=%u stored=%u input=%d output=%d roundtrip=%d\n",
               values[i], (uint32_t)dpb.dpb_max_latency_increase_plus1[2], size, wrote, exact);
    }
}

static void vui(CodedBitstreamContext *ctx)
{
    uint8_t src[64 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (int seed = 0; seed < 16; seed++) {
        for (unsigned i = 0; i < 64; i++)
            src[i] = seed == 0 ? 0 : seed == 1 ? 255 : i * 17 + 23 * seed;
        for (int n = 0; n <= 127; n++) {
            GetBitContext gb;
            H266RawVUI v = {0};
            init_get_bits(&gb, src, n);
            int r = probe_read_vui(ctx, &gb, &v, seed % 4);
            emit(r); emit(get_bits_count(&gb)); fwrite(&v, 1, offsetof(H266RawVUI, extension_data), stdout);
            if (!r) {
                PutBitContext pb; uint8_t out[32] = {0}; init_put_bits(&pb, out, sizeof(out));
                emit(probe_write_vui(ctx, &pb, &v, seed % 4));
                unsigned bits = put_bits_count(&pb); emit(bits); flush_put_bits(&pb); fwrite(out, 1, (bits+7)/8, stdout);
            }
            H266RawExtensionData ext = {0};
            init_get_bits(&gb, src, n);
            unsigned bytes = (n + 7) / 8, cur = n % 7;
            if (seed == 7) av_max_alloc(1);
            r = probe_read_extension(ctx, &gb, &ext, bytes, cur);
            if (seed == 7) av_max_alloc(INT_MAX);
            emit(r); emit(get_bits_count(&gb)); emit(ext.bit_length); emit(!!ext.data_ref);
            if (ext.data) fwrite(ext.data, 1, (ext.bit_length + 7)/8, stdout);
            av_buffer_unref(&ext.data_ref);
        }
    }
}

static void timing(CodedBitstreamContext *ctx)
{
    H266RawSPS *sps = av_mallocz(sizeof(*sps)); CHECK(sps);
    for (unsigned seed = 0; seed < 32; seed++) {
        uint8_t data[128 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        for (unsigned i = 0; i < 128; i++) data[i] = seed == 0 ? 255 : seed * 73 + i * 13;
        for (int bits = 0; bits <= 127; bits += 3) {
            GetBitContext gb;
            H266RawGeneralTimingHrdParameters general = {0};
            init_get_bits(&gb, data, bits);
            emit(cbs_h266_read_general_timing_hrd_parameters(ctx, &gb, &general));
            emit(get_bits_count(&gb)); fwrite(&general, 1, sizeof(general), stdout);
            init_get_bits(&gb, data, bits);
            H266DpbParameters dpb = {0};
            emit(cbs_h266_read_dpb_parameters(ctx, &gb, &dpb, seed % 7, seed % 2));
            emit(get_bits_count(&gb));
            for (unsigned j = 0; j < VVC_MAX_SUBLAYERS; j++) {
                emit(dpb.dpb_max_dec_pic_buffering_minus1[j]);
                emit(dpb.dpb_max_num_reorder_pics[j]);
                emit(dpb.dpb_max_latency_increase_plus1[j]);
            }
            init_get_bits(&gb, data, bits);
            sps->sps_transform_skip_enabled_flag = seed & 1;
            emit(cbs_h266_read_sps_range_extension(ctx, &gb, sps)); emit(get_bits_count(&gb));
            emit(sps->sps_ts_residual_coding_rice_present_in_sh_flag);
            emit(sps->sps_rrc_rice_extension_flag); emit(sps->sps_reverse_last_sig_coeff_enabled_flag);
            for (int du = 0; du < 2; du++) {
                H266RawOlsTimingHrdParameters ols = {0};
                H266RawGeneralTimingHrdParameters g = {.general_nal_hrd_params_present_flag = 1,
                    .general_du_hrd_params_present_flag = du, .hrd_cpb_cnt_minus1 = seed % 3};
                init_get_bits(&gb, data, bits);
                int layer = seed % 7;
                emit(cbs_h266_read_ols_timing_hrd_parameters(ctx, &gb, &ols, layer, layer, &g));
                emit(get_bits_count(&gb)); emit(ols.fixed_pic_rate_general_flag[layer]);
                emit(ols.fixed_pic_rate_within_cvs_flag[layer]); emit(ols.low_delay_hrd_flag[layer]);
                H266RawSubLayerHRDParameters *s = &ols.nal_sub_layer_hrd_parameters;
                fwrite(s->bit_rate_value_minus1[layer], 1, 3 * sizeof(uint32_t), stdout);
                fwrite(s->cpb_size_du_value_minus1[layer], 1, 3 * sizeof(uint32_t), stdout);
                fwrite(s->cbr_flag[layer], 1, 3, stdout);
            }
        }
    }
    av_free(sps);
}
int main(int argc, char **argv)
{
    CodedBitstreamContext *ctx = NULL;
    av_log_set_level(AV_LOG_QUIET);
    CHECK(ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) == 0);
    if (!strcmp(argv[1], "schedules")) schedules(ctx, argc > 2 && atoi(argv[2]));
    if (!strcmp(argv[1], "latency")) latency(ctx, argc > 2 && atoi(argv[2]));
    if (!strcmp(argv[1], "vui")) vui(ctx);
    if (!strcmp(argv[1], "timing")) timing(ctx);
    ff_cbs_close(&ctx);
    return 0;
}
