/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_temporal_framing.h>

typedef struct AV1MergeCall {
    AVBSFContext *bsf;
    AV1FMergeContext *s;
    AVPacket *out;
    int error;
} AV1MergeCall;

static AV1MergeCall *av1m(uint64_t job)
{
    return (AV1MergeCall *)(uintptr_t)job;
}

bool ff_vive_av1m_receive(uint64_t job, uint64_t *state)
{
    AV1MergeCall *call = av1m(job);
    int ret = ff_bsf_get_packet_ref(call->bsf, call->s->in);
    *state = ret < 0 ? (ret == AVERROR_EOF ? 1 : 2) : 0;
    if (ret < 0)
        call->error = ret;
    return true;
}

bool ff_vive_av1m_parse(uint64_t job, uint64_t *units)
{
    AV1MergeCall *call = av1m(job);
    AV1FMergeContext *s = call->s;
    int ret = ff_cbs_read_packet(s->input, &s->frag[s->idx], s->in);
    if (ret < 0) {
        call->error = ret;
        av_log(call->bsf, AV_LOG_ERROR, "Failed to read packet.\n");
        return false;
    }
    *units = s->frag[s->idx].nb_units;
    return true;
}

bool ff_vive_av1m_type(uint64_t job, uint64_t slot, uint64_t *kind)
{
    AV1FMergeContext *s = av1m(job)->s;
    *kind = s->frag[s->idx].units[slot].type;
    return true;
}

bool ff_vive_av1m_insert(uint64_t job, uint64_t slot)
{
    AV1MergeCall *call = av1m(job);
    AV1FMergeContext *s = call->s;
    CodedBitstreamUnit *unit = &s->frag[s->idx].units[slot];
    int ret = ff_cbs_insert_unit_content(&s->frag[!s->idx], -1, unit->type,
                                         unit->content, unit->content_ref);
    if (ret < 0)
        call->error = ret;
    return ret >= 0;
}

bool ff_vive_av1m_emit(uint64_t job)
{
    AV1MergeCall *call = av1m(job);
    AV1FMergeContext *s = call->s;
    int ret = ff_cbs_write_packet(s->output, s->pkt, &s->frag[!s->idx]);
    if (ret < 0) {
        call->error = ret;
        av_log(call->bsf, AV_LOG_ERROR, "Failed to write packet.\n");
        return false;
    }
    av_packet_move_ref(call->out, s->pkt);
    return true;
}

bool ff_vive_av1m_rotate(uint64_t job)
{
    AV1FMergeContext *s = av1m(job)->s;
    s->idx = !s->idx;
    return true;
}

bool ff_vive_av1m_props(uint64_t job, uint64_t *buffered, uint64_t *incoming_pts, uint64_t *buffered_pts)
{
    AV1FMergeContext *s = av1m(job)->s;
    *buffered = !!s->pkt->data;
    *incoming_pts = s->in->pts != AV_NOPTS_VALUE;
    *buffered_pts = s->pkt->pts != AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_av1m_move_props(uint64_t job)
{
    AV1FMergeContext *s = av1m(job)->s;
    av_packet_unref(s->pkt);
    av_packet_move_ref(s->pkt, s->in);
    return true;
}

bool ff_vive_av1m_discard(uint64_t job)
{
    av_packet_unref(av1m(job)->s->in);
    return true;
}

bool ff_vive_av1m_reset(uint64_t job)
{
    AV1FMergeContext *s = av1m(job)->s;
    ff_cbs_fragment_reset(&s->frag[s->idx]);
    return true;
}

bool ff_vive_av1m_reject(uint64_t job, uint64_t reason)
{
    const char *messages[] = { "No OBU in packet.\n", "Missing Temporal Delimiter.\n",
                               "Temporal Delimiter in the middle of a packet.\n" };
    av_log(av1m(job)->bsf, AV_LOG_ERROR, "%s", messages[reason]);
    return false;
}

static int av1_frame_merge_filter(AVBSFContext *bsf, AVPacket *out)
{
    AV1FMergeContext *s = bsf->priv_data;
    AV1MergeCall call = { bsf, s, out, AVERROR_INVALIDDATA };
    uint64_t status;
    if (!vive_temporal_av1_merge((uintptr_t)&call, s->frag[!s->idx].nb_units, &status)) {
        av1_frame_merge_flush(bsf);
        return call.error;
    }
    return status == 2 ? call.error : status == 1 ? AVERROR(EAGAIN) : 0;
}
