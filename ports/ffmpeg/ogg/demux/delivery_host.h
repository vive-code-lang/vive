/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggDelivery {
    AVFormatContext *format;
    struct ogg_publication packet;
} OggDelivery;

bool ff_vive_ogg_delivery_repositioned(uint64_t context, uint64_t *dirty)
{
    OggDelivery *job = (OggDelivery *)(uintptr_t)context;
    *dirty = job->format->io_repositioned;
    return true;
}

bool ff_vive_ogg_delivery_reset(uint64_t context)
{
    OggDelivery *job = (OggDelivery *)(uintptr_t)context;
    ogg_reset(job->format);
    job->format->io_repositioned = 0;
    return true;
}

bool ff_vive_ogg_delivery_next(uint64_t context, uint64_t *result, uint64_t *present)
{
    OggDelivery *job = (OggDelivery *)(uintptr_t)context;
    struct ogg_publication *p = &job->packet;
    *result = ogg_packet(job->format, &p->index, &p->start, &p->size, &p->pos);
    *present = p->index >= 0 && job->format->streams[p->index];
    return true;
}

bool ff_vive_ogg_delivery_properties(uint64_t context, uint64_t *publication, uint64_t *size,
                                     uint64_t *seeking, uint64_t *flags, uint64_t *start, uint64_t *end,
                                     uint64_t *replace, uint64_t *meta, uint64_t *metasize,
                                     uint64_t *extra, uint64_t *extrasize)
{
    OggDelivery *job = (OggDelivery *)(uintptr_t)context;
    struct ogg_publication *p = &job->packet;
    struct ogg *ogg = job->format->priv_data;
    struct ogg_stream *os = p->os = &ogg->streams[p->index];
    p->pts = ogg_calc_pts(job->format, p->index, &p->dts);
    ogg_validate_keyframe(job->format, p->index, p->start, p->size);
    *publication = (uintptr_t)p;
    *size = p->size;
    *seeking = os->keyframe_seek;
    *flags = os->pflags;
    *start = (uint32_t)os->start_trimming;
    *end = (uint32_t)os->end_trimming;
    *replace = os->replace;
    *meta = (uintptr_t)os->new_metadata;
    *metasize = os->new_metadata_size;
    *extra = (uintptr_t)os->new_extradata;
    *extrasize = os->new_extradata_size;
    return true;
}
