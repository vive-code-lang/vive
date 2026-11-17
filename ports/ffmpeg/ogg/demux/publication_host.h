/* SPDX-License-Identifier: LGPL-2.1-or-later */
struct ogg_publication {
    AVPacket *pkt;
    struct ogg_stream *os;
    int index;
    int start;
    int size;
    int64_t pts, dts, pos;
};

bool ff_vive_ogg_packet_allocate(uint64_t handle, uint64_t size, uint64_t *why)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    job->os->keyframe_seek = 0;
    int err = av_new_packet(job->pkt, size);
    if (err < 0) {
        *why = err;
        return false;
    }
    return true;
}

bool ff_vive_ogg_packet_payload(uint64_t handle, uint64_t *why)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    AVPacket *pkt = job->pkt;
    struct ogg_stream *os = job->os;
    pkt->stream_index = job->index;
    if (!vive_ogg_packet_payload(os->buf, os->bufsize, job->start, job->size, pkt->data, pkt->size)) {
        *why = AVERROR_INVALIDDATA;
        return false;
    }
    pkt->pts = job->pts;
    pkt->dts = job->dts;
    pkt->flags = os->pflags;
    pkt->duration = os->pduration;
    pkt->pos = job->pos;
    return true;
}

bool ff_vive_ogg_packet_skip(uint64_t handle, uint64_t start, uint64_t end, uint64_t *why)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    uint8_t *dst = av_packet_new_side_data(job->pkt, AV_PKT_DATA_SKIP_SAMPLES, 10);
    if (!dst) {
        *why = AVERROR(ENOMEM);
        return false;
    }
    if (!vive_ogg_packet_skip_data(start, end, dst, 10)) {
        *why = AVERROR_INVALIDDATA;
        return false;
    }
    job->os->start_trimming = job->os->end_trimming = 0;
    return true;
}

bool ff_vive_ogg_packet_reset_clock(uint64_t handle)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    job->os->replace = 0;
    job->pkt->pts = job->pkt->dts = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_ogg_packet_add(uint64_t handle, uint64_t kind, uint64_t ptr, uint64_t size, uint64_t *why)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    int err = av_packet_add_side_data(job->pkt,
                                      kind ? AV_PKT_DATA_NEW_EXTRADATA : AV_PKT_DATA_STRINGS_METADATA,
                                      (uint8_t *)(uintptr_t)ptr, size);
    if (err < 0) {
        *why = err;
        return false;
    }
    return true;
}

bool ff_vive_ogg_packet_clear(uint64_t handle, uint64_t kind)
{
    struct ogg_publication *job = (void *)(uintptr_t)handle;
    if (kind) {
        job->os->new_extradata = NULL;
        job->os->new_extradata_size = 0;
    } else {
        job->os->new_metadata = NULL;
        job->os->new_metadata_size = 0;
    }
    return true;
}
