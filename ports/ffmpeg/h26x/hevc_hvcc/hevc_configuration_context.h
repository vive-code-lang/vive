/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_hvcc.h>

typedef struct FFViveHevcReload { HEVCContext *s; uint8_t *data; int size; } FFViveHevcReload;

static inline FFViveHevcReload *hevc_reload(uint64_t job)
{
    return (FFViveHevcReload *)(uintptr_t)job;
}

bool ff_vive_hvcc_context_read(uint64_t job, uint64_t *status)
{
    FFViveHevcReload *j = hevc_reload(job);
    HEVCContext *s = j->s;
    *status = (uint32_t)ff_hevc_decode_extradata(j->data, j->size, &s->ps, &s->sei, &s->is_nalff,
                                                &s->nal_length_size, s->avctx->err_recognition,
                                                s->apply_defdispwin, s->avctx);
    return true;
}

bool ff_vive_hvcc_context_slots(uint64_t job, uint64_t *count)
{
    *count = FF_ARRAY_ELEMS(hevc_reload(job)->s->ps.sps_list);
    return true;
}

bool ff_vive_hvcc_context_sequence(uint64_t job, uint64_t i, uint64_t *present)
{
    *present = hevc_reload(job)->s->ps.sps_list[i] != NULL;
    return true;
}

bool ff_vive_hvcc_context_stream(uint64_t job, uint64_t i)
{
    HEVCContext *s = hevc_reload(job)->s;
    export_stream_params(s, s->ps.sps_list[i]);
    return true;
}

bool ff_vive_hvcc_context_views(uint64_t job, uint64_t i, uint64_t *status)
{
    HEVCContext *s = hevc_reload(job)->s;
    *status = (uint32_t)export_multilayer(s, s->ps.sps_list[i]->vps);
    return true;
}

bool ff_vive_hvcc_context_sei(uint64_t job, uint64_t *status)
{
    *status = (uint32_t)export_stream_params_from_sei(hevc_reload(job)->s);
    return true;
}

static int hevc_apply_extra(HEVCContext *s, uint8_t *data, int size, int first)
{
    FFViveHevcReload job = { s, data, size };
    uint64_t status;
    return vive_hevc_apply_configuration((uintptr_t)&job, first, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
