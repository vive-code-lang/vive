/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_PARAMETERS_ADAPTER_H
#define VIVE_AVC_PARAMETERS_ADAPTER_H
#include <vive_avc_cbs_parameters.h>
#include <syntax_field.h>

typedef struct AVCParamJob {
    FFViveCBSSyntax io;
    const char *heading;
    int (*header)(struct AVCParamJob *, void *, unsigned);
    int (*trail)(struct AVCParamJob *);
} AVCParamJob;

static AVCParamJob *avcps_job(uint64_t handle)
{
    return (AVCParamJob *)(uintptr_t)handle;
}

/* FFmpeg stores some syntax elements in narrower fields than the wire limits.
 * Return the value visible in the typed object after a successful read. */
#define AVCPS_ACCESS(symbol, type, expression, label, trace_subs)                      \
bool ff_avcps_field_##symbol(uint64_t handle, uint64_t object, uint64_t index,         \
                             uint64_t op, uint64_t width, uint64_t low,               \
                             uint64_t high, uint64_t *out)                             \
{                                                                                    \
    FFViveCBSSyntax *s = &avcps_job(handle)->io;                                      \
    type *p = (type *)(uintptr_t)object;                                              \
    int64_t value = s->gb ? 0 : p->expression;                                       \
    if (!ffv_cbs_syntax_field(s, op, width, label, trace_subs, low, high, &value))     \
        return false;                                                                \
    if (s->gb)                                                                       \
        p->expression = value;                                                       \
    *out = p->expression;                                                            \
    return true;                                                                     \
}
#define AVCPS_FIELD(symbol, type, member) AVCPS_ACCESS(symbol, type, member, #member, NULL)
#define AVCPS_ARRAY(symbol, type, member, idx) \
    AVCPS_ACCESS(symbol, type, member[index], #member "[" #idx "]", ((const int[]){1, (int)index}))
#include "avc_parameter_members.inc"
#undef AVCPS_ARRAY
#undef AVCPS_FIELD
#undef AVCPS_ACCESS

bool ff_avcps_header(uint64_t handle, uint64_t object, uint64_t type)
{
    AVCParamJob *j = avcps_job(handle);
    ff_cbs_trace_header(j->io.ctx, j->heading);
    j->io.error = j->header(j, (void *)(uintptr_t)object, 1U << type);
    return j->io.error >= 0;
}

bool ff_avcps_trailing(uint64_t handle)
{
    AVCParamJob *j = avcps_job(handle);
    j->io.error = j->trail(j);
    return j->io.error >= 0;
}

bool ff_avcps_hrd_object(uint64_t object, uint64_t vcl, uint64_t *out)
{
    H264RawVUI *vui = (H264RawVUI *)(uintptr_t)object;
    *out = (uintptr_t)(vcl ? &vui->vcl_hrd_parameters : &vui->nal_hrd_parameters);
    return true;
}

bool ff_avcps_vui_object(uint64_t object, uint64_t *out)
{
    *out = (uintptr_t)&((H264RawSPS *)(uintptr_t)object)->vui;
    return true;
}

bool ff_avcps_scaling_object(uint64_t object, uint64_t picture, uint64_t i, uint64_t *out)
{
    if (picture) {
        H264RawPPS *p = (H264RawPPS *)(uintptr_t)object;
        *out = (uintptr_t)(i < 6 ? &p->scaling_list_4x4[i] : &p->scaling_list_8x8[i - 6]);
    } else {
        H264RawSPS *p = (H264RawSPS *)(uintptr_t)object;
        *out = (uintptr_t)(i < 6 ? &p->scaling_list_4x4[i] : &p->scaling_list_8x8[i - 6]);
    }
    return true;
}

bool ff_avcps_select_sps(uint64_t handle, uint64_t id, uint64_t *width, uint64_t *height,
                         uint64_t *depth, uint64_t *chroma)
{
    FFViveCBSSyntax *s = &avcps_job(handle)->io;
    const H264RawSPS *sps = ((CodedBitstreamH264Context *)s->ctx->priv_data)->sps[id];
    if (!sps) {
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "SPS id %d not available.\n", (int)id);
        s->error = AVERROR_INVALIDDATA;
        return false;
    }
    *width = sps->pic_width_in_mbs_minus1;
    *height = sps->pic_height_in_map_units_minus1;
    *depth = sps->bit_depth_luma_minus8;
    *chroma = sps->chroma_format_idc;
    return true;
}

bool ff_avcps_allocate_map(uint64_t handle, uint64_t object, uint64_t size)
{
    FFViveCBSSyntax *s = &avcps_job(handle)->io;
    H264RawPPS *pps = (H264RawPPS *)(uintptr_t)object;
    if (s->gb) {
        pps->slice_group_id_ref = av_buffer_allocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!pps->slice_group_id_ref) {
            s->error = AVERROR(ENOMEM);
            return false;
        }
        pps->slice_group_id = pps->slice_group_id_ref->data;
    } else if (!pps->slice_group_id) {
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "current->slice_group_id must be set for writing.\n");
        s->error = AVERROR_INVALIDDATA;
        return false;
    }
    return true;
}

bool ff_avcps_more_data(uint64_t handle, uint64_t object, uint64_t *out)
{
    FFViveCBSSyntax *s = &avcps_job(handle)->io;
    H264RawPPS *pps = (H264RawPPS *)(uintptr_t)object;
    if (s->gb)
        pps->more_rbsp_data = ff_cbs_h2645_read_more_rbsp_data(s->gb);
    *out = pps->more_rbsp_data;
    return true;
}
#endif
