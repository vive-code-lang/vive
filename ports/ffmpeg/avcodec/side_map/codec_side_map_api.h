/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_side_map.h>
#define CSM_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CSM_PTR(T, p) ((T *)(uintptr_t)(p))

typedef struct CsmTransfer {
    void *destination;
    int *count;
    const void *source;
    int to_frame;
    uint8_t *data;
    AVBufferRef *buffer;
} CsmTransfer;

bool ff_vive_csm_source(uint64_t transfer, uint64_t *kind, uint64_t *data, uint64_t *size)
{
    CsmTransfer *j = CSM_PTR(CsmTransfer, transfer);
    if (j->to_frame) {
        const AVPacketSideData *s = j->source;
        *kind = s->type; *data = CSM_WORD(s->data); *size = s->size;
    } else {
        const AVFrameSideData *s = j->source;
        *kind = s->type; *data = CSM_WORD(s->data); *size = s->size;
    }
    return true;
}
bool ff_vive_csm_count(uint64_t *count) { *count = FF_ARRAY_ELEMS(ff_sd_global_map) - 1; return true; }
bool ff_vive_csm_mapping(uint64_t index, uint64_t *packet, uint64_t *frame)
{ *packet = ff_sd_global_map[index].packet; *frame = ff_sd_global_map[index].frame; return true; }
bool ff_vive_csm_limits(uint64_t *padding, uint64_t *maximum)
{ *padding = AV_INPUT_BUFFER_PADDING_SIZE; *maximum = SIZE_MAX; return true; }
bool ff_vive_csm_errors(uint64_t *invalid, uint64_t *nomem)
{ *invalid = (uint64_t)(int64_t)AVERROR(EINVAL); *nomem = (uint64_t)(int64_t)AVERROR(ENOMEM); return true; }
bool ff_vive_csm_allocate(uint64_t transfer, uint64_t size, uint64_t *ok)
{
    CsmTransfer *j = CSM_PTR(CsmTransfer, transfer);
    if (j->to_frame) {
        j->buffer = av_buffer_alloc(size);
        j->data = j->buffer ? j->buffer->data : NULL;
        *ok = !!j->buffer;
    } else {
        j->data = av_malloc(size);
        *ok = !!j->data;
    }
    return true;
}
bool ff_vive_csm_copy(uint64_t transfer, uint64_t src, uint64_t size, uint64_t capacity)
{
    uint64_t copied;
    return vive_csm_image(CSM_PTR(const uint8_t, src), size, CSM_PTR(CsmTransfer, transfer)->data, capacity, &copied);
}
bool ff_vive_csm_publish(uint64_t transfer, uint64_t kind, uint64_t size, uint64_t flags, uint64_t *added)
{
    CsmTransfer *j = CSM_PTR(CsmTransfer, transfer);
    if (j->to_frame)
        *added = !!av_frame_side_data_add(j->destination, j->count, (enum AVFrameSideDataType)kind,
                                         &j->buffer, (unsigned)flags & ~AV_FRAME_SIDE_DATA_FLAG_NEW_REF);
    else
        *added = !!av_packet_side_data_add(j->destination, j->count, (enum AVPacketSideDataType)kind, j->data, size, 0);
    return true;
}
bool ff_vive_csm_discard(uint64_t transfer)
{
    CsmTransfer *j = CSM_PTR(CsmTransfer, transfer);
    if (j->to_frame) av_buffer_unref(&j->buffer);
    else av_free(j->data);
    return true;
}
static int csm_convert(CsmTransfer *j, unsigned flags)
{
    uint64_t rc;
    av_assert0(vive_csm_convert(CSM_WORD(j), j->to_frame, flags, &rc));
    return (int)rc;
}
int av_packet_side_data_from_frame(AVPacketSideData **sd, int *n, const AVFrameSideData *src, unsigned flags)
{
    CsmTransfer j = {.destination=sd, .count=n, .source=src};
    return csm_convert(&j, flags);
}
int av_packet_side_data_to_frame(AVFrameSideData ***sd, int *n, const AVPacketSideData *src, unsigned flags)
{
    CsmTransfer j = {.destination=sd, .count=n, .source=src, .to_frame=1};
    return csm_convert(&j, flags);
}
