/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_h26x_metadata.h>

typedef struct MetadataJob {
    AVBSFContext *bsf;
    AVPacket *pkt;
    CodedBitstreamFragment *fragment;
    int error;
} MetadataJob;

static inline MetadataJob *metadata_job(uint64_t handle)
{
    return (MetadataJob *)(uintptr_t)handle;
}

static inline bool metadata_result(MetadataJob *job, int err)
{
    if (err < 0)
        job->error = err;
    return err >= 0;
}

#define META_BASE(codec)                                                         \
bool ff_meta_##codec##_type(uint64_t h, uint64_t i, uint64_t *type)               \
{                                                                                \
    *type = metadata_job(h)->fragment->units[i].type;                             \
    return true;                                                                 \
}                                                                                \
bool ff_meta_##codec##_delete(uint64_t h, uint64_t i)                             \
{                                                                                \
    ff_cbs_delete_unit(metadata_job(h)->fragment, i);                             \
    return true;                                                                 \
}

#define META_NAL(codec, RawHeader)                                                \
bool ff_meta_##codec##_nal(uint64_t h, uint64_t i, uint64_t *kind,                \
                           uint64_t *tid, uint64_t *layer)                        \
{                                                                                \
    const RawHeader *nal = metadata_job(h)->fragment->units[i].content;           \
    *kind  = nal ? nal->nal_unit_type : 64;                                       \
    *tid   = nal ? nal->nuh_temporal_id_plus1 : 0;                                \
    *layer = nal ? nal->nuh_layer_id : 0;                                         \
    return true;                                                                 \
}
