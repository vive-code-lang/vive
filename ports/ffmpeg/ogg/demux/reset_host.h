/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_reset_position(uint64_t context, uint64_t *at, uint64_t *first, uint64_t *tracks)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    const struct ogg *ogg = s->priv_data;
    *at = avio_tell(s->pb);
    *first = ffformatcontext(s)->data_offset;
    *tracks = ogg->nstreams;
    return true;
}

bool ff_vive_ogg_reset_slot(uint64_t context, uint64_t index, uint64_t pts, uint64_t zero,
                            uint64_t missing, uint64_t unknown, uint64_t *metadata, uint64_t *extradata)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = &ogg->streams[index];
    os->bufpos = os->pstart = os->psize = zero;
    os->granule = os->sync_pos = missing;
    os->lastpts = pts;
    os->lastdts = unknown;
    os->page_pos = os->nsegs = os->segp = os->incomplete = os->got_data = zero;
    os->start_trimming = os->end_trimming = zero;
    *metadata = (uintptr_t)os->new_metadata;
    *extradata = (uintptr_t)os->new_extradata;
    os->new_metadata = os->new_extradata = NULL;
    os->new_metadata_size = os->new_extradata_size = zero;
    return true;
}

bool ff_vive_ogg_reset_free(uint64_t address)
{
    av_free((void *)(uintptr_t)address);
    return true;
}

bool ff_vive_ogg_reset_finish(uint64_t context, uint64_t missing)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)context;
    struct ogg *ogg = s->priv_data;
    ogg->page_pos = ogg->curidx = missing;
    return true;
}
