/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_metadata.h>

typedef struct MetadataInsert {
    AVBSFContext *bsf;
    CodedBitstreamFragment *frag;
    int error;
} MetadataInsert;

#define METADATA_UNIT(name)                                                     \
bool name(uint64_t fragment, uint64_t index, uint64_t *type, uint64_t *content) \
{                                                                               \
    CodedBitstreamFragment *frag = (void *)(uintptr_t)fragment;                 \
    *type = frag->units[index].type;                                            \
    *content = (uintptr_t)frag->units[index].content;                           \
    return true;                                                                \
}
