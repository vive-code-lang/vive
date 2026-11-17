/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cbs_av1_state_api.h"

bool CBS_AV1_DROP_SEQUENCE(uint64_t job)
{
    CodedBitstreamAV1Context *p = (CodedBitstreamAV1Context *)(uintptr_t)job;
    av_refstruct_unref(&p->sequence_header_ref);
    return true;
}

bool CBS_AV1_DROP_FRAME_HEADER(uint64_t job)
{
    CodedBitstreamAV1Context *p = (CodedBitstreamAV1Context *)(uintptr_t)job;
    av_buffer_unref(&p->frame_header_ref);
    return true;
}

bool CBS_AV1_RESET_REFS(uint64_t job)
{
    CodedBitstreamAV1Context *p = (CodedBitstreamAV1Context *)(uintptr_t)job;
    p->sequence_header = NULL;
    p->frame_header = NULL;
    memset(p->ref, 0, sizeof(p->ref));
    p->operating_point_idc = p->seen_frame_header = p->tile_num = 0;
    return true;
}

static av_cold void cbs_av1_flush(CodedBitstreamContext *ctx)
{
    VIVE_CBS_ROOT(av1_release)((uintptr_t)ctx->priv_data, 0);
}

static av_cold void cbs_av1_close(CodedBitstreamContext *ctx)
{
    VIVE_CBS_ROOT(av1_release)((uintptr_t)ctx->priv_data, 1);
}

#if CBS_AV1_OBU_METADATA
bool CBS_AV1_DROP_METADATA(uint64_t job, uint64_t is_t35)
{
    AV1RawMetadata *m = (AV1RawMetadata *)(uintptr_t)job;
    av_buffer_unref(is_t35 ? &m->metadata.itut_t35.payload_ref : &m->metadata.unknown.payload_ref);
    return true;
}

static void cbs_av1_free_metadata(AVRefStructOpaque unused, void *content)
{
    AV1RawMetadata *m = &((AV1RawOBU *)content)->obu.metadata;
    VIVE_CBS_ROOT(av1_metadata_drop)((uintptr_t)m, m->metadata_type);
}
#endif
