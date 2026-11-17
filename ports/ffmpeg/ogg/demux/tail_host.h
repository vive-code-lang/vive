/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggPacketTail {
    /* The existing header transition accepts this first member as its job. */
    OggHeaderStep header;
    int *stream, *start, *size;
    int64_t *position;
} OggPacketTail;

bool ff_vive_ogg_tail_granule(uint64_t context, uint64_t *granule)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    *granule = job->header.os->granule;
    return true;
}

bool ff_vive_ogg_tail_missing(uint64_t context)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    av_log(job->header.s, AV_LOG_WARNING, "Page at %"PRId64" is missing granule\n",
           job->header.os->page_pos);
    return true;
}

bool ff_vive_ogg_tail_begin(uint64_t context, uint64_t index, uint64_t incomplete, uint64_t *header)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg *ogg = job->header.s->priv_data;
    ogg->curidx = index;
    job->header.os->incomplete = incomplete;
    *header = job->header.os->header;
    return true;
}

bool ff_vive_ogg_tail_prepare(uint64_t context, uint64_t zero, uint64_t *callback)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg_stream *os = job->header.os;
    os->pflags = zero;
    os->pduration = zero;
    *callback = os->codec && os->codec->packet;
    return true;
}

bool ff_vive_ogg_tail_codec(uint64_t context, uint64_t index, uint64_t *status)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg_stream *os = job->header.os;
    *status = os->codec->packet(job->header.s, index);
    return true;
}

bool ff_vive_ogg_tail_error(uint64_t context, uint64_t status)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    av_log(job->header.s, AV_LOG_ERROR, "Packet processing failed: %s\n", av_err2str((int)status));
    return true;
}

bool ff_vive_ogg_tail_range(uint64_t context, uint64_t *start, uint64_t *size,
                            uint64_t *occupied, uint64_t *offset)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg_stream *os = job->header.os;
    *start = os->pstart;
    *size = os->psize;
    *occupied = os->bufpos;
    *offset = os->sync_pos;
    return true;
}

bool ff_vive_ogg_tail_publish(uint64_t context, uint64_t index, uint64_t start,
                              uint64_t size, uint64_t offset)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    if (job->stream)   *job->stream = index;
    if (job->start)    *job->start = start;
    if (job->size)     *job->size = size;
    if (job->position) *job->position = offset;
    return true;
}

bool ff_vive_ogg_tail_advance(uint64_t context, uint64_t start, uint64_t buffered, uint64_t size)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg_stream *os = job->header.os;
    os->pstart = start;
    os->bufpos = buffered;
    os->psize = size;
    os->sync_pos = os->page_pos;
    return true;
}

bool ff_vive_ogg_tail_laces(uint64_t context, uint64_t *cursor, uint64_t *count,
                            uint64_t *last, uint64_t *current)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg_stream *os = job->header.os;
    const struct ogg *ogg = job->header.s->priv_data;
    *cursor = os->segp;
    *count = os->nsegs;
#if CONFIG_LIBVIVE_OGGLACING
    *last = os->last_complete;
#else
    uint64_t size;
    if (!vive_ogg_demux_lace_table(os->segments, os->nsegs, &size, last))
        return false;
#endif
    *current = ogg->curidx;
    return true;
}

bool ff_vive_ogg_tail_mark(uint64_t context, uint64_t end, uint64_t current)
{
    OggPacketTail *job = (OggPacketTail *)(uintptr_t)context;
    struct ogg *ogg = job->header.s->priv_data;
    job->header.os->page_end = end;
    ogg->curidx = current;
    return true;
}
