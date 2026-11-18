/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/dec.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

typedef int Decode(VVCContext *, AVCodecContext *, const H266RawSPS *, int);
Decode old_sps, active_sps;
void pinned_ff_vvc_ps_uninit(VVCParamSets *);

typedef struct State { VVCContext decoder; AVCodecContext *codec; } State;
static State original, candidate;
static unsigned allocations, freed;

static void release_raw(AVRefStructOpaque opaque, void *obj)
{
    freed++;
}
static H266RawSPS *new_raw(void)
{
    H266RawSPS *s = av_refstruct_alloc_ext(sizeof(*s), 0, NULL, release_raw);
    av_assert0(s);
    allocations++;
    return s;
}

static void sample(H266RawSPS *s, int depth, int format, int i)
{
    const int off = 6 * (depth - 8);
    s->sps_bitdepth_minus8 = depth - 8;
    s->sps_chroma_format_idc = format;
    s->sps_seq_parameter_set_id = i % VVC_MAX_SPS_COUNT;
    s->sps_extended_precision_flag = !!(i & 1);
    s->sps_log2_max_pic_order_cnt_lsb_minus4 = i % 11;
    s->sps_log2_ctu_size_minus5 = i % 3;
    s->sps_log2_min_luma_coding_block_size_minus2 = i % 3;
    s->sps_max_luma_transform_size_64_flag = !!(i & 8);
    s->sps_log2_transform_skip_max_size_minus2 = i % 4;
    s->sps_six_minus_max_num_merge_cand = i % 6;
    s->sps_six_minus_max_num_ibc_merge_cand = (i / 2) % 6;
    s->sps_gpm_enabled_flag = i % 5 != 3;
    s->sps_max_num_merge_cand_minus_max_num_gpm_cand = !!(i & 1);
    s->sps_log2_parallel_merge_level_minus2 = i % 4;
    s->sps_ladf_enabled_flag = !!(i & 4);
    s->sps_num_ladf_intervals_minus2 = i % 4;
    for (int j = 0; j < 4; j++) s->sps_ladf_delta_threshold_minus1[j] = 3*i + j;
    s->sps_same_qp_table_for_chroma_flag = !!(i & 2);
    s->sps_joint_cbcr_enabled_flag = !!(i & 1);
    for (int t = 0; t < 3; t++) {
        /* Include a negative first knot, followed by a nonnegative knot. */
        int start = (i % 7 == 0 && off) ? -off : (i*3 + t) % 8;
        s->sps_qp_table_start_minus26[t] = start - 26;
        s->sps_num_points_in_qp_table_minus1[t] = 1 + i % 4;
        for (int j = 0; j <= s->sps_num_points_in_qp_table_minus1[t]; j++) {
            int dx = j == 0 && start < 0 ? -start + 1 : 1 + (j+t+i)%5;
            int dy = j == 0 && start < 0 ? -start + 2 : (i+2*t+j)%6;
            s->sps_delta_qp_in_val_minus1[t][j] = dx - 1;
            s->sps_delta_qp_diff_val[t][j] = (dx - 1) ^ dy;
        }
    }
    s->sps_max_sublayers_minus1 = i % 3;
    s->sps_dpb_params.dpb_max_num_reorder_pics[i%3] = i % 5;
    s->sps_vui_parameters_present_flag = i % 5 != 0;
    s->vui.vui_aspect_ratio_info_present_flag = i % 7 != 0;
    s->vui.vui_aspect_ratio_idc = i % 11 == 2 ? 255 : i % 19;
    s->vui.vui_sar_width = 11 + i % 29; s->vui.vui_sar_height = 7 + i % 43;
    s->vui.vui_colour_description_present_flag = (i % 3) != 0;
    s->vui.vui_colour_primaries = i % 33;
    s->vui.vui_transfer_characteristics = i % 29;
    s->vui.vui_matrix_coeffs = i % 23;
    s->vui.vui_full_range_flag = !!(i & 1);
}

static int common(H266RawSPS *r, int clvss, int a_rc, int b_rc)
{
    int id = r->sps_seq_parameter_set_id;
    int ra = old_sps(&original.decoder, original.codec, r, clvss);
    int rb = active_sps(&candidate.decoder, candidate.codec, r, clvss);
    AVCodecContext *a = original.codec, *b = candidate.codec;
    VVCSPS const *x = original.decoder.ps.sps_list[id], *y = candidate.decoder.ps.sps_list[id];
    if (ra != a_rc || rb != b_rc) {
        fprintf(stderr,"SPS depth %d format %u id %d: statuses %d/%d, expected %d/%d\n",
                r->sps_bitdepth_minus8+8,r->sps_chroma_format_idc,id,ra,rb,a_rc,b_rc);
        return 1;
    }
    if (!!x != !!y || (x && memcmp(x,y,sizeof(*x))) ||
        original.decoder.ps.sps_id_used != candidate.decoder.ps.sps_id_used ||
        original.decoder.seq_decode != candidate.decoder.seq_decode ||
        a->has_b_frames != b->has_b_frames || a->sample_aspect_ratio.num != b->sample_aspect_ratio.num ||
        a->sample_aspect_ratio.den != b->sample_aspect_ratio.den || a->color_range != b->color_range ||
        a->color_primaries != b->color_primaries || a->color_trc != b->color_trc || a->colorspace != b->colorspace) {
        fprintf(stderr,"derived SPS or stream metadata differs for depth %d, format %u, id %d\n",r->sps_bitdepth_minus8+8,r->sps_chroma_format_idc,id);
        return 1;
    }
    return 0;
}

int main(void)
{
    unsigned histories = 0, refused = 0;
    av_log_set_level(AV_LOG_QUIET);
    State *states[] = {&original, &candidate};
    for (int k = 0; k < 2; k++) {
        State *s = states[k]; s->codec = avcodec_alloc_context3(NULL); av_assert0(s->codec);
        s->codec->priv_data = &s->decoder; s->decoder.seq_decode = 253;
        s->codec->width = 1920; s->codec->height = 1080;
    }
    for (int depth = 8; depth <= 12; depth += 2) for (int fmt = 0; fmt <= 3; fmt++) for (int i = 0; i < 128; i++) {
        H266RawSPS *r = new_raw(), *copy = new_raw();
        sample(r,depth,fmt,i);
        memcpy(copy,r,sizeof(*r));
        if (common(r,1,0,0)) return 1;
        const VVCSPS *old = candidate.decoder.ps.sps_list[r->sps_seq_parameter_set_id];
        if (common(r,0,0,0) || common(copy,0,0,0) || old != candidate.decoder.ps.sps_list[r->sps_seq_parameter_set_id]) return 1;
        copy->sps_extended_precision_flag ^= 1;
        if (common(copy,0,AVERROR_INVALIDDATA,AVERROR_INVALIDDATA) || common(copy,1,0,0)) return 1;
        av_refstruct_unref(&r); av_refstruct_unref(&copy); histories += 5;
    }
    H266RawSPS *r = new_raw();
    sample(r,16,1,3);
    if (common(r,1,AVERROR(ENOMEM),AVERROR_INVALIDDATA)) return 1;
    refused++;
    sample(r,10,1,4);
    r->sps_delta_qp_in_val_minus1[0][0] = 181;
    if (common(r,1,AVERROR(ENOMEM),AVERROR(EINVAL))) return 1;
    refused++;
    sample(r,12,1,7);
    r->sps_seq_parameter_set_id = 15;
    av_max_alloc(1);
    int bad = common(r,1,AVERROR(ENOMEM),AVERROR(ENOMEM));
    av_max_alloc(SIZE_MAX);
    if (bad) return 1;
    refused++;
    av_refstruct_unref(&r);
    pinned_ff_vvc_ps_uninit(&original.decoder.ps);
    ff_vvc_ps_uninit(&candidate.decoder.ps);
    for (int k = 0; k < 2; k++) {
        states[k]->codec->priv_data = NULL;
        avcodec_free_context(&states[k]->codec);
    }
    if (freed != allocations) return 1;
    printf("%u SPS/cache transitions, %u independently classified refusals, all %u raw objects released\n",
           histories, refused, freed);
    return 0;
}
