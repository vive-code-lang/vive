/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_demux_api.h"

typedef struct {
    AVFormatContext *s;
    AVPacket *pkt;
    AVStream *st;
    const AVBitStreamFilter *filter;
    uint8_t header[MAX_OBU_HEADER_SIZE + AV_INPUT_BUFFER_PADDING_SIZE];
} ViveAV1Demux;

bool ff_vive_a1d_filter(uint64_t job, uint64_t *found)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    j->filter = av_bsf_get_by_name("av1_frame_merge");
    *found = !!j->filter;
    return true;
}

bool ff_vive_a1d_stream(uint64_t job, uint64_t *made)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    j->st = avformat_new_stream(j->s, NULL);
    *made = !!j->st;
    return true;
}

bool ff_vive_a1d_describe(uint64_t job, uint64_t pts_bits, uint64_t time_num, uint64_t time_den)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    j->st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
    j->st->codecpar->codec_id = AV_CODEC_ID_AV1;
    ffstream(j->st)->need_parsing = AVSTREAM_PARSE_HEADERS;
    j->st->avg_frame_rate = c->framerate;
    avpriv_set_pts_info(j->st, pts_bits, time_num, time_den);
    return true;
}

bool ff_vive_a1d_alloc(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *status = av_bsf_alloc(j->filter, &c->bsf);
    return true;
}

bool ff_vive_a1d_copy(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *status = avcodec_parameters_copy(c->bsf->par_in, j->st->codecpar);
    return true;
}

bool ff_vive_a1d_start(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *status = av_bsf_init(c->bsf);
    return true;
}

bool ff_vive_a1d_close(uint64_t job)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    av_bsf_free(&c->bsf);
    return true;
}

bool ff_vive_a1d_log(uint64_t job, uint64_t reason)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    static const char *const messages[] = {"av1_frame_merge bitstream filter not found. This is a bug, please report it.",
            "Failed to send packet to av1_frame_merge filter", "av1_frame_merge filter failed to send output packet",
            "Failed to read obu", "Failed to get packet for obu"};
    av_log(reason >= 3 ? (void *)j->s->priv_data : (void *)j->s, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

bool ff_vive_a1d_send(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *status = av_bsf_send_packet(c->bsf, j->pkt);
    return true;
}

bool ff_vive_a1d_receive(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *status = av_bsf_receive_packet(c->bsf, j->pkt);
    return true;
}

bool ff_vive_a1d_packet_read(uint64_t job, uint64_t size, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    *status = av_get_packet(j->s->pb, j->pkt, size);
    return true;
}

bool ff_vive_a1d_eof(uint64_t job, uint64_t *ended)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    *ended = !!avio_feof(j->s->pb);
    return true;
}

bool ff_vive_a1d_at_temporal(uint64_t job)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    c->pos = avio_tell(j->s->pb);
    return true;
}

bool ff_vive_a1d_pending(uint64_t job, uint64_t *temporal, uint64_t *frame)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    *temporal = c->temporal_unit_size;
    *frame = c->frame_unit_size;
    return true;
}

bool ff_vive_a1d_temporal(uint64_t job, uint64_t value)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    c->temporal_unit_size = value;
    return true;
}

bool ff_vive_a1d_frame(uint64_t job, uint64_t value)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    c->frame_unit_size = value;
    return true;
}

bool ff_vive_a1d_byte(uint64_t job, uint64_t *byte, uint64_t *error, uint64_t *ended)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    *byte = avio_r8(j->s->pb);
    *error = j->s->pb->error;
    *ended = j->s->pb->eof_reached;
    return true;
}

bool ff_vive_a1d_position(uint64_t job, uint64_t pos)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    j->pkt->pos = pos;
    return true;
}

bool ff_vive_a1d_flush(uint64_t job)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    AV1DemuxContext *c = j->s->priv_data;
    av_bsf_flush(c->bsf);
    j->s->io_repositioned = 0;
    return true;
}

static int av1_read_header(AVFormatContext *s)
{
    ViveAV1Demux j = {.s=s};
    uint64_t status;
    return vive_av1_demux_open((uintptr_t)&j, AVERROR(ENOMEM), AVERROR_BUG, &status) ? (int)status : AVERROR_BUG;
}

static int av1_read_close(AVFormatContext *s)
{
    ViveAV1Demux j = {.s=s};
    vive_av1_demux_close((uintptr_t)&j);
    return 0;
}
