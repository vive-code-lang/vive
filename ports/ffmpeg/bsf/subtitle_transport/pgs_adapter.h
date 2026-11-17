/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_subtitle_transport.h>

typedef struct PGSMergeContext {
    AVPacket *buffer_pkt, *in;
    uint8_t state[2];
} PGSMergeContext;

typedef struct {
    AVBSFContext *bsf;
    PGSMergeContext *s;
    AVPacket *out;
    int ret;
} PGSCall;

static PGSCall *pgs_call(uint64_t ref)
{
    return (PGSCall *)(uintptr_t)ref;
}

bool ff_vive_pgs_input_flags(uint64_t ref, uint64_t flags)
{
    pgs_call(ref)->s->in->flags = flags;
    return true;
}

bool ff_vive_pgs_copy_props(uint64_t ref)
{
    PGSCall *call = pgs_call(ref);
    call->ret = av_packet_copy_props(call->s->buffer_pkt, call->s->in);
    return call->ret >= 0;
}

bool ff_vive_pgs_append(uint64_t ref, uint64_t size)
{
    PGSCall *call = pgs_call(ref);
    AVPacket *dst = call->s->buffer_pkt;
    int pos = dst->size;
    call->ret = av_grow_packet(dst, size);
    if (call->ret < 0)
        return false;
    memcpy(dst->data + pos, call->s->in->data, size);
    return true;
}

bool ff_vive_pgs_release_input(uint64_t ref)
{
    av_packet_unref(pgs_call(ref)->s->in);
    return true;
}

bool ff_vive_pgs_advance(uint64_t ref, uint64_t size)
{
    AVPacket *in = pgs_call(ref)->s->in;
    in->data += size;
    in->size -= size;
    return true;
}

bool ff_vive_pgs_emit(uint64_t ref, uint64_t buffered, uint64_t flags)
{
    PGSCall *call = pgs_call(ref);
    AVPacket *src = buffered ? call->s->buffer_pkt : call->s->in;
    src->flags |= flags;
    av_packet_move_ref(call->out, src);
    return true;
}

bool ff_vive_pgs_parse_warning(uint64_t ref)
{
    av_log(pgs_call(ref)->bsf, AV_LOG_WARNING, "Failed to parse PGS segments.\n");
    return true;
}

static void frame_merge_flush(AVBSFContext *bsf)
{
    PGSMergeContext *s = bsf->priv_data;
    memset(s->state, 0, sizeof(s->state));
    av_packet_unref(s->in);
    av_packet_unref(s->buffer_pkt);
}

static int frame_merge_filter(AVBSFContext *bsf, AVPacket *out)
{
    PGSMergeContext *s = bsf->priv_data;
    int ret = s->in->data ? 0 : ff_bsf_get_packet_ref(bsf, s->in);
    int drain = ret == AVERROR_EOF && s->buffer_pkt->data;
    if (ret < 0 && !drain)
        return ret;
    PGSCall call = { bsf, s, out, AVERROR_INVALIDDATA };
    uint64_t waiting;
    if (!vive_pgs_merge((uintptr_t)&call, s->in->data, s->in->size, s->state,
                        sizeof(s->state), s->buffer_pkt->size, s->in->flags, drain, &waiting)) {
        frame_merge_flush(bsf);
        return call.ret < 0 ? call.ret : AVERROR_INVALIDDATA;
    }
    return waiting ? AVERROR(EAGAIN) : 0;
}
