/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggAssembly {
    AVFormatContext *format;
    struct ogg_stream *stream;
} OggAssembly;

bool ff_vive_ogg_assembly_page(uint64_t context, uint64_t *status, uint64_t *stream)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    int index = -1;
    *status = ogg_read_page(job->format, &index, 0);
    *stream = index;
    return true;
}

bool ff_vive_ogg_assembly_track(uint64_t context, uint64_t index, uint64_t *known, uint64_t *header)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    struct ogg *ogg = job->format->priv_data;
    struct ogg_stream *os = job->stream = &ogg->streams[index];
    av_log(job->format, AV_LOG_TRACE, "ogg_packet: idx=%d pstart=%d psize=%d segp=%d nsegs=%d\n",
           (int)index, os->pstart, os->psize, os->segp, os->nsegs);
    *known = os->codec != NULL;
    *header = os->header;
    return true;
}

bool ff_vive_ogg_assembly_identify(uint64_t context, uint64_t *found)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    struct ogg_stream *os = job->stream;
    os->codec = ogg_find_codec(os->buf, os->bufpos);
    *found = os->codec != NULL;
    return true;
}

bool ff_vive_ogg_assembly_unknown(uint64_t context)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    av_log(job->format, AV_LOG_WARNING, "Codec not found\n");
    job->stream->header = 0;
    return true;
}

bool ff_vive_ogg_assembly_window(uint64_t context, uint64_t *segment, uint64_t *extent,
                                 uint64_t *complete, uint64_t *partial)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    struct ogg_stream *os = job->stream;
    uint64_t next, occupied;
    *segment = os->segp;
    *extent = os->psize;
#if CONFIG_LIBVIVE_OGGLACING
    uint64_t piece;
    int done;
    if (next_piece(os, &piece, &done) < 0)
        return false;
    next = os->segp;
    *complete = done;
    occupied = (uint32_t)(os->psize + piece);
    *partial = occupied != 0;
#else
    if (!vive_ogg_assembly_piece(os->segments, os->nsegs, os->segp, os->psize,
                                 &next, &occupied, complete, partial))
        return false;
#endif
    os->segp = next;
    os->psize = occupied;
    return true;
}

bool ff_vive_ogg_assembly_carry(uint64_t context, uint64_t partial)
{
    OggAssembly *job = (OggAssembly *)(uintptr_t)context;
    struct ogg *ogg = job->format->priv_data;
    ogg->curidx = -1;
    job->stream->incomplete = partial;
    job->stream = NULL;
    return true;
}
