/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_temporal_framing.h>

typedef struct AV1SplitCall {
    AVBSFContext *bsf;
    AV1FSplitContext *s;
    AVPacket *out;
    int error;
} AV1SplitCall;

static AV1SplitCall *av1s(uint64_t job)
{
    return (AV1SplitCall *)(uintptr_t)job;
}

bool ff_vive_av1s_receive(uint64_t job)
{
    AV1SplitCall *call = av1s(job);
    call->error = ff_bsf_get_packet_ref(call->bsf, call->s->buffer_pkt);
    return call->error >= 0;
}

bool ff_vive_av1s_parse(uint64_t job, uint64_t *parsed)
{
    AV1SplitCall *call = av1s(job);
    AV1FSplitContext *s = call->s;
    *parsed = ff_cbs_read_packet(s->cbc, &s->temporal_unit, s->buffer_pkt) >= 0;
    if (!*parsed)
        av_log(call->bsf, AV_LOG_WARNING, "Failed to parse temporal unit.\n");
    return true;
}

bool ff_vive_av1s_count(uint64_t job, uint64_t *count)
{
    *count = av1s(job)->s->temporal_unit.nb_units;
    return true;
}

bool ff_vive_av1s_unit(uint64_t job, uint64_t index, uint64_t *kind, uint64_t *length)
{
    CodedBitstreamUnit *unit = &av1s(job)->s->temporal_unit.units[index];
    *kind = unit->type;
    *length = unit->data_size;
    return true;
}

bool ff_vive_av1s_frame(uint64_t job, uint64_t index, uint64_t *existing,
                        uint64_t *shown, uint64_t *tiles)
{
    CodedBitstreamUnit *unit = &av1s(job)->s->temporal_unit.units[index];
    AV1RawOBU *obu = unit->content;
    const AV1RawFrameHeader *frame = unit->type == AV1_OBU_FRAME ?
                                     &obu->obu.frame.header : &obu->obu.frame_header;
    *existing = frame->show_existing_frame;
    *shown = frame->show_frame;
    *tiles = frame->tile_cols * frame->tile_rows;
    return true;
}

bool ff_vive_av1s_tile(uint64_t job, uint64_t index, uint64_t *end)
{
    AV1RawOBU *obu = av1s(job)->s->temporal_unit.units[index].content;
    *end = obu->obu.tile_group.tg_end;
    return true;
}

bool ff_vive_av1s_slice(uint64_t job, uint64_t index, uint64_t length)
{
    AV1SplitCall *call = av1s(job);
    AV1FSplitContext *s = call->s;
    call->error = av_packet_ref(call->out, s->buffer_pkt);
    if (call->error < 0)
        return false;
    call->out->data = (uint8_t *)s->temporal_unit.units[index].data;
    call->out->size = length;
    s->buffer_pkt->data += length;
    s->buffer_pkt->size -= length;
    return true;
}

bool ff_vive_av1s_hide_pts(uint64_t job)
{
    av1s(job)->out->pts = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_av1s_forward(uint64_t job)
{
    AV1SplitCall *call = av1s(job);
    av_packet_move_ref(call->out, call->s->buffer_pkt);
    ff_cbs_fragment_reset(&call->s->temporal_unit);
    return true;
}

bool ff_vive_av1s_release(uint64_t job)
{
    AV1FSplitContext *s = av1s(job)->s;
    av_packet_unref(s->buffer_pkt);
    ff_cbs_fragment_reset(&s->temporal_unit);
    return true;
}

bool ff_vive_av1s_warn(uint64_t job, uint64_t reason)
{
    const char *messages[] = {
        "Large scale tiles are unsupported.\n",
        "Unexpected Tile Group OBU found before a Frame Header.\n",
        "Frame Header OBU found when Tile data for a previous frame was expected.\n",
        "Frame OBU found when Tile data for a previous frame was expected.\n"
    };
    av_log(av1s(job)->bsf, reason ? AV_LOG_WARNING : AV_LOG_VERBOSE, "%s", messages[reason]);
    return true;
}

static int av1_frame_split_filter(AVBSFContext *bsf, AVPacket *out)
{
    AV1FSplitContext *s = bsf->priv_data;
    AV1SplitCall call = { bsf, s, out, AVERROR_INVALIDDATA };
    uint64_t cursor, completed, frames;
    if (!vive_temporal_av1_split((uintptr_t)&call, !!s->buffer_pkt->data, s->cur_frame_idx,
                                 s->cur_frame, s->nb_frames, &cursor, &completed, &frames)) {
        av_packet_unref(out);
        ff_vive_av1s_release((uintptr_t)&call);
        return call.error;
    }
    s->cur_frame_idx = cursor;
    s->cur_frame = completed;
    s->nb_frames = frames;
    return 0;
}
