/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_aps.h"

typedef struct VVCAdaptation {
    VVCParamSets *ps;
    const H266RawAPS *raw;
    VVCALF *alf;
    VVCScalingList *scaling;
} VVCAdaptation;

static av_always_inline VVCAdaptation *vaps(uint64_t handle)
{
    return (VVCAdaptation *)(uintptr_t)handle;
}

static void vaps_free_alf(AVRefStructOpaque opaque, void *object)
{
    VVCALF *alf = object;
    av_refstruct_unref(&alf->r);
}

bool ff_vive_vaps_new_alf(uint64_t handle, uint64_t *ok)
{
    VVCAdaptation *a = vaps(handle);
    a->alf = av_refstruct_alloc_ext(sizeof(*a->alf), 0, NULL, vaps_free_alf);
    *ok = a->alf != NULL;
    return true;
}

bool ff_vive_vaps_new_scaling(uint64_t handle, uint64_t *ok)
{
    VVCAdaptation *a = vaps(handle);
    a->scaling = av_refstruct_allocz(sizeof(*a->scaling));
    *ok = a->scaling != NULL;
    return true;
}

bool ff_vive_vaps_alf_syntax(uint64_t handle, uint64_t *luma, uint64_t *chroma,
                             uint64_t *n, uint64_t *cb, uint64_t *cr, uint64_t *ncb, uint64_t *ncr)
{
    const H266RawAPS *r = vaps(handle)->raw;
    *luma = r->alf_luma_filter_signal_flag;
    *chroma = r->alf_chroma_filter_signal_flag;
    *n = r->alf_chroma_num_alt_filters_minus1;
    *cb = r->alf_cc_cb_filter_signal_flag;
    *cr = r->alf_cc_cr_filter_signal_flag;
    *ncb = r->alf_cc_cb_filters_signalled_minus1;
    *ncr = r->alf_cc_cr_filters_signalled_minus1;
    return true;
}

bool ff_vive_vaps_alf_count(uint64_t handle, uint64_t bank, uint64_t count)
{
    VVCALF *alf = vaps(handle)->alf;
    uint8_t *field[] = { &alf->num_chroma_filters, &alf->num_cc_filters[0], &alf->num_cc_filters[1] };
    *field[bank - 1] = count;
    return true;
}

#define VAPS_IN(a) (const uint8_t *)(a), sizeof(a)
#define VAPS_OUT(a) (uint8_t *)(a), sizeof(a)

bool ff_vive_vaps_alf_rows(uint64_t handle, uint64_t bank, uint64_t rows, uint64_t cols,
                          uint64_t remap, uint64_t exponential)
{
    VVCAdaptation *a = vaps(handle);
    const H266RawAPS *r = a->raw;
    VVCALF *alf = a->alf;
    struct Bank {
        const uint8_t *magnitude; size_t magnitudes;
        const uint8_t *sign; size_t signs;
        const uint8_t *clip; size_t clips;
        uint8_t *coeff; size_t coefficients;
        uint8_t *indices; size_t index_bytes;
    } banks[] = {
        { VAPS_IN(r->alf_luma_coeff_abs), VAPS_IN(r->alf_luma_coeff_sign),
          VAPS_IN(r->alf_luma_clip_idx), VAPS_OUT(alf->luma_coeff), VAPS_OUT(alf->luma_clip_idx) },
        { VAPS_IN(r->alf_chroma_coeff_abs), VAPS_IN(r->alf_chroma_coeff_sign),
          VAPS_IN(r->alf_chroma_clip_idx), VAPS_OUT(alf->chroma_coeff), VAPS_OUT(alf->chroma_clip_idx) },
        { VAPS_IN(r->alf_cc_cb_mapped_coeff_abs), VAPS_IN(r->alf_cc_cb_coeff_sign),
          NULL, 0, VAPS_OUT(alf->cc_coeff[0]), NULL, 0 },
        { VAPS_IN(r->alf_cc_cr_mapped_coeff_abs), VAPS_IN(r->alf_cc_cr_coeff_sign),
          NULL, 0, VAPS_OUT(alf->cc_coeff[1]), NULL, 0 },
    };
    const struct Bank *b = &banks[bank];
    return vive_vvc_aps_coefficients(b->magnitude, b->magnitudes, b->sign, b->signs, b->clip, b->clips,
        VAPS_IN(r->alf_luma_coeff_delta_idx), b->coeff, b->coefficients, b->indices, b->index_bytes,
        rows, cols, remap, exponential, HAVE_BIGENDIAN);
}

bool ff_vive_vaps_derive_scaling(uint64_t handle)
{
    VVCAdaptation *a = vaps(handle);
    const H266RawAPS *r = a->raw;
    return vive_vvc_aps_scaling(VAPS_IN(r->scaling_list_copy_mode_flag), VAPS_IN(r->scaling_list_pred_mode_flag),
        VAPS_IN(r->scaling_list_pred_id_delta), VAPS_IN(r->scaling_list_dc_coef), VAPS_IN(r->scaling_list_delta_coef),
        VAPS_IN(ff_vvc_diag_scan_x), VAPS_IN(ff_vvc_diag_scan_y),
        VAPS_OUT(a->scaling->scaling_matrix_rec), VAPS_OUT(a->scaling->scaling_matrix_dc_rec),
        r->aps_chroma_present_flag, sizeof(ff_vvc_diag_scan_x[0]) + sizeof(ff_vvc_diag_scan_x[0][0]));
}
#undef VAPS_IN
#undef VAPS_OUT

bool ff_vive_vaps_publish_alf(uint64_t handle, uint64_t id)
{
    VVCAdaptation *a = vaps(handle);
    av_refstruct_replace(&a->alf->r, a->raw);
    av_refstruct_replace(&a->ps->alf_list[id], a->alf);
    av_refstruct_unref(&a->alf);
    return true;
}
bool ff_vive_vaps_publish_lmcs(uint64_t handle, uint64_t id)
{
    VVCAdaptation *a = vaps(handle);
    av_refstruct_replace(&a->ps->lmcs_list[id], a->raw);
    return true;
}
bool ff_vive_vaps_publish_scaling(uint64_t handle, uint64_t id)
{
    VVCAdaptation *a = vaps(handle);
    av_refstruct_replace(&a->ps->scaling_list[id], a->scaling);
    av_refstruct_unref(&a->scaling);
    return true;
}

int ff_vvc_decode_aps(VVCParamSets *ps, const CodedBitstreamUnit *unit)
{
    VVCAdaptation job = { .ps = ps, .raw = unit->content_ref };
    const H266RawAPS *r = job.raw;
    uint64_t status;
    av_assert0(vive_vvc_aps_publish((uintptr_t)&job, r != NULL, r ? r->aps_params_type : 0,
        r ? r->aps_adaptation_parameter_set_id : 0, (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR(ENOMEM), &status));
    return (int32_t)status;
}
