/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_h265.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/refstruct.h"

/* Construct legal, sparse syntax that rarely occurs together in conformance
 * streams. The native writer independently encodes these records. */
static void populate_vps(H265RawVPS *v)
{
    v->vps_max_sub_layers_minus1 = 2;
    v->vps_temporal_id_nesting_flag = 1;
    v->vps_sub_layer_ordering_info_present_flag = 1;
    v->vps_max_layer_id = 1;
    v->vps_max_layers_minus1 = 1;
    v->vps_base_layer_internal_flag = 1;
    v->vps_num_layer_sets_minus1 = 1;
    v->layer_id_included_flag[0][0] = 1;
    v->layer_id_included_flag[0][1] = 0;
    v->layer_id_included_flag[1][1] = 1;
    v->profile_tier_level.general_profile_idc = 9;
    for (int i = 0; i < 2; i++) {
        v->profile_tier_level.sub_layer_profile_present_flag[i] = 1;
        v->profile_tier_level.sub_layer_level_present_flag[i] = 1;
        v->profile_tier_level.sub_layer_profile_idc[i] = i ? 9 : 2;
        v->profile_tier_level.sub_layer_level_idc[i] = 90;
    }
    v->vps_timing_info_present_flag = 1;
    v->vps_num_units_in_tick = 1001;
    v->vps_time_scale = 60000;
    v->vps_poc_proportional_to_timing_flag = 1;
    v->vps_num_hrd_parameters = 1;
    v->cprms_present_flag[0] = 1;
    H265RawHRDParameters *h = &v->hrd_parameters[0];
    memset(h, 0, sizeof(*h));
    h->nal_hrd_parameters_present_flag = h->vcl_hrd_parameters_present_flag = 1;
    h->sub_pic_hrd_params_present_flag = 1;
    for (int i = 0; i < 3; i++) {
        h->fixed_pic_rate_general_flag[i] = h->fixed_pic_rate_within_cvs_flag[i] = 1;
        h->cpb_cnt_minus1[i] = 2;
        for (int k = 0; k < 3; k++) {
            h->nal_sub_layer_hrd_parameters[i].bit_rate_value_minus1[k] = i * 7 + k;
            h->vcl_sub_layer_hrd_parameters[i].cpb_size_du_value_minus1[k] = i * 5 + k;
        }
    }
}

static void populate_sps(H265RawSPS *s)
{
    s->sps_extension_present_flag = s->sps_range_extension_flag = s->sps_scc_extension_flag = 1;
    s->transform_skip_rotation_enabled_flag = s->extended_precision_processing_flag = 1;
    s->palette_mode_enabled_flag = s->sps_palette_predictor_initializer_present_flag = 1;
    s->palette_max_size = 7;
    s->sps_num_palette_predictor_initializer_minus1 = 2;
    for (int c = 0; c < 3; c++)
        for (int i = 0; i < 3; i++) s->sps_palette_predictor_initializers[c][i] = 11*c+i;
    s->scaling_list_enabled_flag = s->sps_scaling_list_data_present_flag = 1;
    memset(&s->scaling_list, 0, sizeof(s->scaling_list));
    s->scaling_list.scaling_list_pred_mode_flag[2][3] = 1;
    s->scaling_list.scaling_list_delta_coeff[2][3][17] = -17;
    s->num_short_term_ref_pic_sets = 2;
    memset(s->st_ref_pic_set, 0, sizeof(s->st_ref_pic_set));
    H265RawSTRefPicSet *a = &s->st_ref_pic_set[0], *b = &s->st_ref_pic_set[1];
    a->num_negative_pics = a->num_positive_pics = 1;
    a->delta_poc_s0_minus1[0] = a->delta_poc_s1_minus1[0] = 1;
    a->used_by_curr_pic_s0_flag[0] = a->used_by_curr_pic_s1_flag[0] = 1;
    b->inter_ref_pic_set_prediction_flag = 1;
    for (int i = 0; i < 3; i++) b->use_delta_flag[i] = b->used_by_curr_pic_flag[i] = 1;
    b->num_negative_pics = 1;
    b->num_positive_pics = 2;
    b->delta_poc_s1_minus1[1] = 1;
    b->used_by_curr_pic_s0_flag[0] = b->used_by_curr_pic_s1_flag[0] = b->used_by_curr_pic_s1_flag[1] = 1;
}

static void populate_pps(H265RawPPS *p)
{
    p->pps_extension_present_flag = p->pps_range_extension_flag = p->pps_multilayer_extension_flag = 1;
    p->pps_scc_extension_flag = p->pps_palette_predictor_initializer_present_flag = 1;
    p->residual_adaptive_colour_transform_enabled_flag = p->pps_slice_act_qp_offsets_present_flag = 1;
    p->pps_num_palette_predictor_initializer = 2;
    p->monochrome_palette_flag = 0;
    p->pps_palette_predictor_initializers[2][1] = 37;
    p->num_ref_loc_offsets = 1;
    p->ref_loc_offset_layer_id[0] = 7;
    p->scaled_ref_layer_offset_present_flag[0] = 1;
    p->scaled_ref_layer_left_offset[7] = -5;
    p->phase_hor_chroma_plus8[7] = 8;
    p->colour_mapping_enabled_flag = p->cm_octant_depth = p->cm_y_part_num_log2 = 1;
    p->cm_ref_layer_id[0] = 7;
    p->split_octant_flag[0] = 1;
    p->coded_res_flag[3][1][0][2] = 1;
    p->res_coeff_q[3][1][0][2][2] = 2;
    p->res_coeff_r[3][1][0][2][2] = 13;
    p->res_coeff_s[3][1][0][2][2] = 1;
}

static void log_message(void *unused, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log ");
        vprintf(fmt, args);
    }
}

static void read_trace(void *unused, GetBitContext *r, int length, const char *name,
                       const int *indices, int64_t value)
{
    printf("%d/%d %s", get_bits_count(r), length, name);
    if (indices) for (int i = 1; i <= indices[0]; i++) printf(" %d", indices[i]);
    printf(" = %"PRId64"\n", value);
}

static void write_trace(void *unused, PutBitContext *w, int length, const char *name,
                        const int *indices, int64_t value)
{
    printf("%d/%d %s", put_bits_count(w), length, name);
    if (indices) for (int i = 1; i <= indices[0]; i++) printf(" %d", indices[i]);
    printf(" = %"PRId64"\n", value);
}

static void write_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *u, int capacity)
{
    AVBufferRef *b = av_buffer_allocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    init_put_bits(&pb, b->data, capacity);
    int err = ctx->codec->write_unit(ctx, u, &pb);
    int bits = put_bits_count(&pb);
    printf("write %u %d %d %d\n", u->type, capacity, err, bits);
    flush_put_bits(&pb);
    fwrite(b->data, 1, (bits + 7) / 8, stdout);
    putchar('\n');
    if (!err && capacity > 2) {
        CodedBitstreamUnit d = {.type = u->type, .data_size = (bits + 7) / 8, .data_ref = b, .data = b->data};
        err = ctx->codec->read_unit(ctx, &d);
        printf("roundtrip %u %d\n", u->type, err);
        av_refstruct_unref(&d.content_ref);
    }
    av_buffer_unref(&b);
}

int main(void)
{
    CodedBitstreamContext *c = NULL;
    uint8_t head[6];
    if (ff_cbs_init(&c, AV_CODEC_ID_HEVC, NULL) < 0) return 1;
    av_log_set_callback(log_message);
    c->trace_enable = 1;
    c->trace_read_callback = read_trace;
    c->trace_write_callback = write_trace;
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        unsigned mode = head[0], type = head[1], size = AV_RB32(head+2);
        if (mode == 4) {
            ff_cbs_flush(c);
            continue;
        }
        CodedBitstreamUnit u = {.type = type, .data_size = size};
        u.data_ref = av_buffer_allocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!u.data_ref || fread(u.data_ref->data, 1, size, stdin) != size) return 1;
        u.data = u.data_ref->data;
        int err = c->codec->read_unit(c, &u);
        printf("read %u %u %d\n", type, size, err);
        if (err >= 0 && mode) {
            if (mode == 2) {
                if (type == HEVC_NAL_VPS) populate_vps(u.content);
                if (type == HEVC_NAL_SPS) populate_sps(u.content);
                if (type == HEVC_NAL_PPS) populate_pps(u.content);
            } else if (mode == 3) {
                /* Inferred writes, unsupported extension syntax and scope
                 * lookup errors must retain their native cursor and status. */
                if (type == HEVC_NAL_VPS) ((H265RawVPS *)u.content)->layer_id_included_flag[0][0] = 0;
                if (type == HEVC_NAL_SPS) ((H265RawSPS *)u.content)->sps_3d_extension_flag = 1;
                if (type == HEVC_NAL_PPS) ((H265RawPPS *)u.content)->pps_seq_parameter_set_id = 15;
            }
            printf("mode %u %u\n", type, mode);
            if (mode == 1) write_unit(c, &u, 2);
            write_unit(c, &u, 65536);
        }
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    ff_cbs_close(&c);
    return ferror(stdin) || ferror(stdout);
}
