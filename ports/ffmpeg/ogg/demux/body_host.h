/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct OggPageBody {
    AVFormatContext *format;
    AVIOContext *input;
    uint32_t serial;
    int probing;
    int64_t start;
} OggPageBody;

static struct ogg_stream *body_stream(uint64_t context, uint64_t index)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    struct ogg *ogg = job->format->priv_data;
    return &ogg->streams[index];
}

bool ff_vive_ogg_body_window(uint64_t context, uint64_t stream, uint64_t *capacity, uint64_t *used)
{
    struct ogg_stream *os = body_stream(context, stream);
    *capacity = os->bufsize;
    *used = os->bufpos;
    return true;
}

bool ff_vive_ogg_body_resize(uint64_t context, uint64_t stream, uint64_t allocation,
                             uint64_t capacity, uint64_t *code)
{
    struct ogg_stream *os = body_stream(context, stream);
    uint8_t *next = av_realloc(os->buf, allocation);
    *code = next ? 0 : AVERROR(ENOMEM);
    if (next) {
        os->buf = next;
        os->bufsize = capacity;
    }
    return true;
}

bool ff_vive_ogg_body_buffer(uint64_t context, uint64_t stream, uint64_t *pointer)
{
    struct ogg_stream *os = body_stream(context, stream);
    *pointer = (uintptr_t)(os->buf + os->bufpos);
    return true;
}

bool ff_vive_ogg_body_allocate(uint64_t size, uint64_t *pointer)
{
    *pointer = (uintptr_t)av_malloc(size);
    return true;
}

bool ff_vive_ogg_body_release(uint64_t pointer)
{
    av_free((void *)(uintptr_t)pointer);
    return true;
}

bool ff_vive_ogg_body_input(uint64_t context, uint64_t pointer, uint64_t size, uint64_t *got)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    *got = avio_read(job->input, (uint8_t *)(uintptr_t)pointer, size);
    return true;
}

bool ff_vive_ogg_body_checksum(uint64_t context, uint64_t *value)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    *value = (uint32_t)ffio_get_checksum(job->input);
    return true;
}

bool ff_vive_ogg_body_issue(uint64_t context, uint64_t kind)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    av_log(job->format, AV_LOG_ERROR, "%s", kind == 1 ? "CRC mismatch!\n" : "Invalid Ogg vers!\n");
    return true;
}

bool ff_vive_ogg_body_retry(uint64_t context)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    avio_seek(job->input, job->start, SEEK_SET);
    return true;
}

bool ff_vive_ogg_body_tracks(uint64_t context, uint64_t *count, uint64_t *saved)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    struct ogg *ogg = job->format->priv_data;
    *count = ogg->nstreams;
    *saved = !!ogg->state;
    return true;
}

bool ff_vive_ogg_body_admit(uint64_t context, uint64_t action, uint64_t pointer,
                            uint64_t size, uint64_t *result)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    AVFormatContext *s = job->format;
    switch (action) {
    case 0:
        *result = ogg_new_stream(s, job->serial);
        break;
    case 1:
        *result = ogg_replace_stream(s, job->serial, (char *)(uintptr_t)pointer, size, job->probing);
        break;
    case 2:
        avpriv_report_missing_feature(s, "Changing stream parameters in multistream ogg");
        *result = AVERROR_PATCHWELCOME;
        break;
    default:
        av_log(s, AV_LOG_ERROR, "New streams are not supposed to be added "
               "in between Ogg context save/restore operations.\n");
        *result = AVERROR_BUG;
    }
    return true;
}

bool ff_vive_ogg_body_failed(uint64_t context)
{
    OggPageBody *job = (OggPageBody *)(uintptr_t)context;
    av_log(job->format, AV_LOG_ERROR, "failed to create or replace stream\n");
    return true;
}

bool ff_vive_ogg_body_transfer(uint64_t context, uint64_t stream, uint64_t pointer, uint64_t size)
{
    struct ogg_stream *os = body_stream(context, stream);
    return vive_ogg_body_copy((const uint8_t *)(uintptr_t)pointer, size,
                              os->buf + os->bufpos, os->bufsize - os->bufpos);
}
