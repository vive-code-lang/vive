/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavcodec/cbs.h"
#include "libavcodec/vvc/ps.h"

__typeof__(ff_vvc_decode_aps) stock_ff_vvc_decode_aps;
static VVCParamSets stock, checked;
static int released;
static void release_raw(AVRefStructOpaque opaque, void *object) { released++; }

static int equal_sets(void)
{
    for (int i = 0; i < VVC_MAX_ALF_COUNT; i++) {
        const VVCALF *a = stock.alf_list[i], *b = checked.alf_list[i];
        if (!a != !b || (a && memcmp(a,b,sizeof(*a)))) return 0;
    }
    for (int i = 0; i < VVC_MAX_SL_COUNT; i++) {
        const VVCScalingList *a = stock.scaling_list[i], *b = checked.scaling_list[i];
        if (!a != !b || (a && memcmp(a,b,sizeof(*a)))) return 0;
    }
    return !memcmp(stock.lmcs_list, checked.lmcs_list, sizeof(checked.lmcs_list));
}

static void alf(H266RawAPS *a, unsigned seed)
{
    a->alf_luma_filter_signal_flag = !!(seed & 1);
    a->alf_chroma_filter_signal_flag = !!(seed & 2);
    a->alf_cc_cb_filter_signal_flag = !!(seed & 4);
    a->alf_cc_cr_filter_signal_flag = !!(seed & 8);
    a->alf_chroma_num_alt_filters_minus1 = (seed / 3) % ALF_NUM_FILTERS_CHROMA;
    a->alf_cc_cb_filters_signalled_minus1 = (seed / 7) % ALF_NUM_FILTERS_CC;
    a->alf_cc_cr_filters_signalled_minus1 = (seed / 13) % ALF_NUM_FILTERS_CC;
    for (int i = 0; i < ALF_NUM_FILTERS_LUMA; i++) {
        a->alf_luma_coeff_delta_idx[i] = (i*11 + seed) % ALF_NUM_FILTERS_LUMA;
        for (int c = 0; c < ALF_NUM_COEFF_LUMA; c++) {
            a->alf_luma_coeff_abs[i][c] = (i*37 + c*11 + seed) & 63;
            a->alf_luma_coeff_sign[i][c] = (i+c+seed)&1;
            a->alf_luma_clip_idx[i][c] = (i+2*c+seed)&3;
        }
    }
    for (int i = 0; i < ALF_NUM_FILTERS_CHROMA; i++)
        for (int c = 0; c < ALF_NUM_COEFF_CHROMA; c++) {
            a->alf_chroma_coeff_abs[i][c] = (i + c*19 + seed) & 63;
            a->alf_chroma_coeff_sign[i][c] = (c+seed)&1;
            a->alf_chroma_clip_idx[i][c] = (i+c+seed)&3;
        }
    for (int i = 0; i < ALF_NUM_FILTERS_CC; i++) for (int c = 0; c < ALF_NUM_COEFF_CC; c++) {
        a->alf_cc_cb_mapped_coeff_abs[i][c] = (seed+i+c)&7;
        a->alf_cc_cr_mapped_coeff_abs[i][c] = (seed+i+2*c)&7;
        a->alf_cc_cb_coeff_sign[i][c] = (seed+i)&1;
        a->alf_cc_cr_coeff_sign[i][c] = (seed+c)&1;
    }
}

static void scaling(H266RawAPS *a, unsigned seed)
{
    a->aps_chroma_present_flag = seed & 1;
    for (int i = 0; i < SL_MAX_ID; i++) {
        int luma = i % 3 == 2 || i == 27;
        /* CBS infers copy mode for matrices absent from a monochrome APS. */
        int copy = (!a->aps_chroma_present_flag && !luma) || (seed+i) % 3 == 0;
        a->scaling_list_copy_mode_flag[i] = copy;
        a->scaling_list_pred_mode_flag[i] = !copy && (seed+i) % 3 == 1;
        a->scaling_list_pred_id_delta[i] = i && (copy || a->scaling_list_pred_mode_flag[i]) ? (seed + i) % (i+1) : 0;
        if (i >= SL_START_16x16) a->scaling_list_dc_coef[i - SL_START_16x16] = (seed*61 + i) % 251 - 125;
        for (int j = 0; j < 64; j++) a->scaling_list_delta_coef[i][j] = (seed + i*13 + j*31) % 251 - 125;
    }
}

static void compare(const CodedBitstreamUnit *u, int expected, int seed)
{
    int a = stock_ff_vvc_decode_aps(&stock,u), b = ff_vvc_decode_aps(&checked,u);
    if (a != expected || a != b || !equal_sets()) {
        fprintf(stderr,"APS case %d: status %d/%d, expected %d\n",seed,a,b,expected);
        abort();
    }
}

int main(void)
{
    int allocated = 0, refusals = 0, changes = 0;
    CodedBitstreamUnit unit = {0};
    compare(&unit, AVERROR_INVALIDDATA, -1);
    for (int seed = 0; seed < 256; seed++) for (int kind = 0; kind < 4; kind++) {
        H266RawAPS *a = av_refstruct_alloc_ext(sizeof(*a),0,NULL,release_raw);
        av_assert0(a); allocated++;
        a->aps_params_type = kind; a->aps_adaptation_parameter_set_id = seed % (kind == VVC_ASP_TYPE_ALF ? 8 : 4);
        alf(a,seed); scaling(a,seed); unit.content_ref = a;
        if (kind == VVC_ASP_TYPE_ALF || kind == VVC_ASP_TYPE_SCALING) {
            av_max_alloc(1); compare(&unit,AVERROR(ENOMEM),seed); av_max_alloc(INT_MAX);
            refusals++;
        }
        compare(&unit,0,seed); changes++;
        av_refstruct_unref(&a);
    }
    ff_vvc_ps_uninit(&stock); ff_vvc_ps_uninit(&checked);
    av_assert0(allocated == released);
    printf("%d APS updates matched, %d allocation refusals preserved previous ALF/scaling lists, %d input objects released\n",
           changes,refusals,released);
    return 0;
}
