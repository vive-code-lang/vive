/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SkeletonStream {
    AVFormatContext *format;
    AVStream *stream;
    struct ogg_stream *ogg;
} SkeletonStream;

bool ff_vive_skeleton_classify(uint64_t context)
{
    ((SkeletonStream *)(uintptr_t)context)->stream->codecpar->codec_type = AVMEDIA_TYPE_DATA;
    return true;
}

bool ff_vive_skeleton_clock(uint64_t context, uint64_t numerator, uint64_t denominator)
{
    SkeletonStream *job = (SkeletonStream *)(uintptr_t)context;
    avpriv_set_pts_info(job->stream, 64, 1, denominator);
    job->ogg->lastpts = job->stream->start_time = numerator;
    return true;
}

bool ff_vive_skeleton_find(uint64_t context, uint64_t serial, uint64_t *index, uint64_t *prior)
{
    struct ogg *ogg = ((SkeletonStream *)(uintptr_t)context)->format->priv_data;
    int target = ogg_find_stream(ogg, serial);
    *index = target;
    *prior = target < 0 ? OGG_NOGRANULE_VALUE : ogg->streams[target].start_granule;
    return true;
}

bool ff_vive_skeleton_install(uint64_t context, uint64_t index, uint64_t granule)
{
    struct ogg *ogg = ((SkeletonStream *)(uintptr_t)context)->format->priv_data;
    ogg->streams[index].start_granule = granule;
    return true;
}

bool ff_vive_skeleton_warn(uint64_t context, uint64_t reason, uint64_t first, uint64_t second)
{
    SkeletonStream *job = (SkeletonStream *)(uintptr_t)context;
    static const char *const descriptions[] = {
        "Unknown skeleton version %d.%d\n", "Serial number in fisbone doesn't match any stream\n",
        "Multiple fisbone for the same stream\n",
    };
    av_log(job->format, AV_LOG_WARNING, descriptions[reason], (int)first, (int)second);
    return true;
}

static int skeleton_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    SkeletonStream job = { s, s->streams[idx], &ogg->streams[idx] };
    uint64_t result;
    return vive_ogg_skeleton_read((uintptr_t)&job, job.ogg->buf + job.ogg->pstart, job.ogg->psize,
                                  job.ogg->flags & OGG_FLAG_EOS, &result) ? (int)result : -1;
}
