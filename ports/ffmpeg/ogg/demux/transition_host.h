/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggHeaderStep {
    AVFormatContext *s;
    struct ogg_stream *os;
    int index;
} OggHeaderStep;

bool ff_vive_ogg_step_header(uint64_t handle, uint64_t *reply, uint64_t *start,
                             uint64_t *size, uint64_t *count)
{
    OggHeaderStep *job = (OggHeaderStep *)(uintptr_t)handle;
    int ret = job->os->codec->header(job->s, job->index);
    *reply = ret;
    if (ret < 0) {
        av_log(job->s, AV_LOG_ERROR, "Header processing failed: %s\n", av_err2str(ret));
        return false;
    }
    *start = job->os->pstart;
    *size  = job->os->psize;
    *count = job->os->nb_header;
    return true;
}

bool ff_vive_ogg_step_offset_state(uint64_t handle, uint64_t *prior, uint64_t *current,
                                   uint64_t *tracks)
{
    OggHeaderStep *job = (OggHeaderStep *)(uintptr_t)handle;
    struct ogg *ogg = job->s->priv_data;
    *prior   = ffformatcontext(job->s)->data_offset;
    *current = job->os->sync_pos;
    *tracks  = ogg->nstreams;
    return true;
}

bool ff_vive_ogg_step_position(uint64_t handle, uint64_t track, uint64_t *partial,
                               uint64_t *position)
{
    OggHeaderStep *job = (OggHeaderStep *)(uintptr_t)handle;
    struct ogg *ogg = job->s->priv_data;
    const struct ogg_stream *os = ogg->streams + track;
    *partial  = os->incomplete;
    *position = os->sync_pos;
    return true;
}

bool ff_vive_ogg_step_restore(uint64_t handle, uint64_t seg, uint64_t size, uint64_t start)
{
    OggHeaderStep *job = (OggHeaderStep *)(uintptr_t)handle;
    struct ogg *ogg = job->s->priv_data;
    job->os->header = 0;
    job->os->segp   = seg;
    job->os->psize  = size;
    ogg->headers    = 1;
    ffformatcontext(job->s)->data_offset = start;
    return true;
}

bool ff_vive_ogg_step_advance(uint64_t handle, uint64_t reply, uint64_t position, uint64_t count)
{
    OggHeaderStep *job = (OggHeaderStep *)(uintptr_t)handle;
    job->os->header    = reply;
    job->os->nb_header = count;
    job->os->pstart    = position;
    job->os->psize     = 0;
    return true;
}
