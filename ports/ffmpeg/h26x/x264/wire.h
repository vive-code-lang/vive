/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_x264.h"

typedef struct VXWire {
    AVCodecContext *av;
    AVPacket *packet;
    x264_nal_t *nal;
    int count;
} VXWire;
static inline VXWire *vxwire(uint64_t ref) { return (VXWire *)(uintptr_t)ref; }
static inline X264Context *vxowner(VXWire *job) { return job->av->priv_data; }

bool ff_vx_headers(uint64_t ref, uint64_t *size, uint64_t *count, uint64_t *annexb)
{
    VXWire *job = vxwire(ref);
    X264Context *x = vxowner(job);
    *size = (int64_t)x264_encoder_headers(x->enc, &job->nal, &job->count);
    *count = job->count;
    *annexb = x->params.b_annexb;
    return true;
}
bool ff_vx_nal(uint64_t ref, uint64_t i, uint64_t *kind, uint64_t *size)
{
    const x264_nal_t *n = &vxwire(ref)->nal[i];
    *kind = n->i_type;
    *size = n->i_payload;
    return true;
}
bool ff_vx_sei_note(uint64_t ref, uint64_t i)
{
    VXWire *job = vxwire(ref);
    av_log(job->av, AV_LOG_INFO, "%s\n", job->nal[i].p_payload + 25);
    return true;
}
bool ff_vx_sei_allocate(uint64_t ref, uint64_t len, uint64_t *ok)
{
    X264Context *x = vxowner(vxwire(ref));
    x->sei_size = len;
    x->sei = av_malloc(len);
    *ok = x->sei != NULL;
    return true;
}
bool ff_vx_sei_copy(uint64_t ref, uint64_t i, uint64_t size)
{
    VXWire *job = vxwire(ref);
    return vive_x264_copy(job->nal[i].p_payload, size, vxowner(job)->sei, size);
}
bool ff_vx_extra_allocate(uint64_t ref, uint64_t size, uint64_t *ok)
{
    AVCodecContext *av = vxwire(ref)->av;
    av->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    *ok = av->extradata != NULL;
    return true;
}
bool ff_vx_extra_copy(uint64_t ref, uint64_t i, uint64_t at, uint64_t size)
{
    VXWire *job = vxwire(ref);
    return vive_x264_copy(job->nal[i].p_payload, size, job->av->extradata + at, size);
}
bool ff_vx_extra_finish(uint64_t ref, uint64_t size)
{
    vxwire(ref)->av->extradata_size = size;
    return true;
}
bool ff_vx_write_avcc(uint64_t ref, uint64_t s, uint64_t p, uint64_t *rc)
{
    VXWire *job = vxwire(ref);
    const x264_nal_t *a = &job->nal[s], *b = &job->nal[p];
    uint64_t used;
    bool ok = vive_x264_avcc(a->p_payload, a->i_payload, b->p_payload, b->i_payload,
                             job->av->extradata, a->i_payload + b->i_payload + 7, &used);
    if (ok) job->av->extradata_size = used;
    *rc = ok ? 0 : (int64_t)AVERROR_INVALIDDATA;
    return true;
}
bool ff_vx_packet_allocate(uint64_t ref, uint64_t size, uint64_t *rc)
{
    VXWire *job = vxwire(ref);
    *rc = (int64_t)ff_get_encode_buffer(job->av, job->packet, size, 0);
    return true;
}
bool ff_vx_packet_copy(uint64_t ref, uint64_t prefix, uint64_t size)
{
    VXWire *job = vxwire(ref);
    return vive_x264_copy(vxowner(job)->sei, prefix, job->packet->data, prefix) &&
           vive_x264_copy(job->nal[0].p_payload, size, job->packet->data + prefix, size);
}
bool ff_vx_sei_size(uint64_t ref, uint64_t size)
{
    vxowner(vxwire(ref))->sei_size = (int32_t)size;
    return true;
}
static int encode_nals(AVCodecContext *av, AVPacket *pkt, const x264_nal_t *nal, int count)
{
    VXWire job = { av, pkt, (x264_nal_t *)nal, count };
    uint64_t result;
    av_assert0(vive_x264_packet((uintptr_t)&job, count, (int64_t)vxowner(&job)->sei_size, &result));
    return (int32_t)result;
}
static int set_extradata(AVCodecContext *av)
{
    VXWire job = { .av = av };
    uint64_t result;
    av_assert0(vive_x264_extradata((uintptr_t)&job, CONFIG_LIBX264_ENCODER,
                                  (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_EXTERNAL, &result));
    return (int32_t)result;
}
