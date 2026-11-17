/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h266.c"

static void emit(uint32_t v) { fwrite(&v, sizeof(v), 1, stdout); }
static void trace_field(const char *name, const int *subs, int64_t value)
{
    fwrite(name, 1, strlen(name) + 1, stdout);
    emit(value); emit(subs ? subs[0] : 0);
    if (subs) for (int i = 1; i <= subs[0]; i++) emit(subs[i]);
}
static void tr_read(void *ctx, GetBitContext *gb, int n, const char *name, const int *subs, int64_t value)
{ emit(get_bits_count(gb)); emit(n); trace_field(name, subs, value); }
static void tr_write(void *ctx, PutBitContext *pb, int n, const char *name, const int *subs, int64_t value)
{ emit(put_bits_count(pb)); emit(n); trace_field(name, subs, value); }

static void values(H266RawAPS *a, int type, unsigned seed, int prefix)
{
    memset(a, 0, sizeof(*a));
    a->nal_unit_header.nal_unit_type = prefix ? VVC_PREFIX_APS_NUT : VVC_SUFFIX_APS_NUT;
    a->nal_unit_header.nuh_temporal_id_plus1 = 1;
    a->aps_params_type = type;
    a->aps_adaptation_parameter_set_id = type == 1 ? 3 : type < 3 ? 7 : 31;
    a->aps_chroma_present_flag = seed & 1;
    if (type == 0) {
        a->alf_luma_filter_signal_flag = seed % 4 != 0;
        if (a->alf_luma_filter_signal_flag) {
            a->alf_luma_num_filters_signalled_minus1 = seed == 7 ? 24 : seed % 3;
            a->alf_luma_clip_flag = seed & 1;
            for (int i=0; i<25; i++) a->alf_luma_coeff_delta_idx[i] = i % (a->alf_luma_num_filters_signalled_minus1 + 1);
            for (int f=0; f<=a->alf_luma_num_filters_signalled_minus1; f++) for (int j=0; j<12; j++) {
                int x = a->alf_luma_coeff_abs[f][j] = (f + j) % 5 ? (128 - j) : 0;
                a->alf_luma_coeff_sign[f][j] = !!x && j % 2;
                a->alf_luma_clip_idx[f][j] = a->alf_luma_clip_flag ? j % 4 : 0;
            }
        }
        if (a->aps_chroma_present_flag) {
            a->alf_chroma_filter_signal_flag = 1;
            a->alf_chroma_clip_flag = 1;
            a->alf_chroma_num_alt_filters_minus1 = 7;
            a->alf_cc_cb_filter_signal_flag = 1;
            a->alf_cc_cr_filter_signal_flag = 1;
            a->alf_cc_cb_filters_signalled_minus1 = 3;
            a->alf_cc_cr_filters_signalled_minus1 = 1;
            for (int i=0; i<8; i++) for (int j=0; j<6; j++) {
                a->alf_chroma_coeff_abs[i][j] = i*j;
                a->alf_chroma_coeff_sign[i][j] = i*j != 0 && (i & 1);
                a->alf_chroma_clip_idx[i][j] = (i+j) % 4;
            }
            for (int i=0; i<4; i++) for (int j=0; j<7; j++) {
                a->alf_cc_cb_mapped_coeff_abs[i][j] = j % 8;
                a->alf_cc_cb_coeff_sign[i][j] = j & 1;
                a->alf_cc_cr_mapped_coeff_abs[i][j] = i <= 1 ? (j + 1) % 8 : 0;
                a->alf_cc_cr_coeff_sign[i][j] = i <= 1 && (j & 1);
            }
        }
    } else if (type == 1) {
        a->lmcs_min_bin_idx = seed;
        a->lmcs_delta_max_bin_idx = seed == 6 ? 14 : seed;
        a->lmcs_delta_cw_prec_minus1 = 3 + seed;
        for (int i=0; i<16; i++) {
            a->lmcs_delta_abs_cw[i] = i & 7;
            a->lmcs_delta_sign_cw_flag[i] = (i & 7) && (i & 1);
        }
        a->lmcs_delta_abs_crs = a->aps_chroma_present_flag ? 7 : 0;
        a->lmcs_delta_sign_crs_flag = a->aps_chroma_present_flag;
    } else if (type == 2) {
        for (int id=0; id<28; id++) {
            int included = a->aps_chroma_present_flag || id % 3 == 2 || id == 27;
            int copied = a->scaling_list_copy_mode_flag[id] = !included || (id + seed) % 4 == 0;
            a->scaling_list_pred_mode_flag[id] = !copied && id % 3;
            if (!copied) {
                if (id > 13) a->scaling_list_dc_coef[id-14] = id & 1 ? -128 : 127;
                for (int i=0; i<64; i++) a->scaling_list_delta_coef[id][i] = (int)((17*i + 3*id) & 255) - 128;
            }
        }
    }
}

int main(void)
{
    static uint8_t extension[] = {0xb9, 0x84};
    CodedBitstreamContext *ctx = NULL;
    av_log_set_level(AV_LOG_QUIET);
    if (ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) return 1;
    ctx->trace_read_callback = tr_read; ctx->trace_write_callback = tr_write;
    for (int type=0; type<8; type++) for (int seed=0; seed<8; seed++) for (int prefix=0; prefix<2; prefix++) {
        H266RawAPS aps;
        values(&aps, type, seed, prefix);
        if (seed & 2) {
            aps.aps_extension_flag = 1;
            aps.extension_data.data = extension;
            aps.extension_data.bit_length = 9;
        }
        uint8_t data[8192 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        PutBitContext pb; init_put_bits(&pb, data, 8192);
        ctx->trace_enable = seed == 5;
        int wr = cbs_h266_write_aps(ctx, &pb, &aps, prefix);
        int count = put_bits_count(&pb); emit(wr); emit(count); flush_put_bits(&pb);
        fwrite(data, 1, (count + 7)/8, stdout);
        if (type == 1 && seed == 6) { if (wr != AVERROR_INVALIDDATA) return 2; }
        else if (wr != 0) return 3;
        int lengths[] = {count, count > 0 ? count-1 : 0, count/2, 17};
        for (unsigned k=0; k<FF_ARRAY_ELEMS(lengths); k++) {
            H266RawAPS read = {0}; GetBitContext gb;
            init_get_bits(&gb, data, lengths[k]);
            emit(cbs_h266_read_aps(ctx, &gb, &read, prefix));
            emit(get_bits_count(&gb));
            fwrite(&read, 1, offsetof(H266RawAPS, extension_data), stdout);
            emit(read.extension_data.bit_length);
            if (read.extension_data.data)
                fwrite(read.extension_data.data, 1, (read.extension_data.bit_length + 7)/8, stdout);
            av_buffer_unref(&read.extension_data.data_ref);
        }
    }
    ff_cbs_close(&ctx);
    return 0;
}
