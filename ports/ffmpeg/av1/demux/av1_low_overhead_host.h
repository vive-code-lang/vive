/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_a1d_seekback(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    *status = ffio_ensure_seekback(j->s->pb, MAX_OBU_HEADER_SIZE);
    return true;
}

bool ff_vive_a1d_prefix(uint64_t job, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    *status = avio_read(j->s->pb, j->header, MAX_OBU_HEADER_SIZE);
    return true;
}

bool ff_vive_a1d_span(uint64_t job, uint64_t length, uint64_t *status)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    int64_t payload;
    int type;
#if !CONFIG_LIBVIVE_AV1_OBU
    memset(j->header+length, 0, AV_INPUT_BUFFER_PADDING_SIZE);
#endif
    *status = read_obu_with_size(j->header, length, &payload, &type);
    return true;
}

bool ff_vive_a1d_rewind(uint64_t job, uint64_t length)
{
    ViveAV1Demux *j = (ViveAV1Demux *)(uintptr_t)job;
    avio_seek(j->s->pb, -(int64_t)length, SEEK_CUR);
    return true;
}

static int obu_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    ViveAV1Demux j = {.s=s, .pkt=pkt};
    uint64_t status;
    return vive_av1_low_overhead_packet((uintptr_t)&j, s->io_repositioned, AVERROR(EAGAIN), AVERROR_EOF, AVERROR_INVALIDDATA,
                                        &status) ? (int)status : AVERROR_BUG;
}
