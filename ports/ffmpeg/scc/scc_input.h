/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <vive_scc.h>

static const uint8_t scc_signature[] = "Scenarist_SCC V1.0";

bool ff_vive_scc_peek(uint64_t job, uint64_t *value)
{
    *value = ff_text_peek_r8((void *)(uintptr_t)job);
    return true;
}

bool ff_vive_scc_take(uint64_t job)
{
    ff_text_r8((void *)(uintptr_t)job);
    return true;
}

bool ff_vive_scc_prefix(uint64_t job, uint64_t *score)
{
    uint8_t prefix[sizeof(scc_signature) - 1];
    ff_text_read((void *)(uintptr_t)job, (char *)prefix, sizeof(prefix));
    return vive_scc_probe(prefix, sizeof(prefix), scc_signature, sizeof(prefix), AVPROBE_SCORE_MAX, score);
}

static int scc_probe(const AVProbeData *p)
{
    FFTextReader reader;
    uint64_t score;
    ff_text_init_buf(&reader, p->buf, p->buf_size);
    return vive_scc_probe_reader((uintptr_t)&reader, &score) ? score : 0;
}

typedef struct {
    AVFormatContext *format;
    FFTextReader reader;
    AVPacket *last;
    char line[4096];
    uint8_t caption[4096];
    int error;
} SCCInput;

bool ff_vive_scc_stream(uint64_t job, uint64_t ticks)
{
    SCCInput *input = (void *)(uintptr_t)job;
    AVStream *stream = avformat_new_stream(input->format, NULL);
    ff_text_init_avio(input->format, &input->reader, input->format->pb);
    if (!stream) {
        input->error = AVERROR(ENOMEM);
        return false;
    }
    avpriv_set_pts_info(stream, 64, 1, ticks);
    stream->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    stream->codecpar->codec_id = AV_CODEC_ID_EIA_608;
    return true;
}

bool ff_vive_scc_line(uint64_t job, uint64_t *pos, uint64_t *length)
{
    SCCInput *input = (void *)(uintptr_t)job;
    *pos = ff_text_pos(&input->reader);
    *length = (uint64_t)(int64_t)ff_subtitles_read_line(&input->reader, input->line, sizeof(input->line));
    return true;
}

bool ff_vive_scc_eof(uint64_t job, uint64_t *flag)
{
    SCCInput *input = (void *)(uintptr_t)job;
    *flag = ff_text_eof(&input->reader);
    return true;
}

bool ff_vive_scc_time(uint64_t job, uint64_t length, uint64_t prior,
                      uint64_t *valid, uint64_t *stamp, uint64_t *delta)
{
    SCCInput *input = (void *)(uintptr_t)job;
    uint64_t effect;
    if (!vive_scc_time((const uint8_t *)input->line, length, prior, valid, stamp, delta, &effect))
        return false;
    if (effect)
        errno = effect == 1 ? EINVAL : ERANGE;
    return true;
}

bool ff_vive_scc_words(uint64_t job, uint64_t length, uint64_t cursor,
                       uint64_t *next, uint64_t *count, uint64_t *split)
{
    SCCInput *input = (void *)(uintptr_t)job;
    return vive_scc_words((const uint8_t *)input->line, length, cursor, input->caption,
                          sizeof(input->caption), next, count, split);
}

bool ff_vive_scc_insert(uint64_t job, uint64_t pos, uint64_t stamp, uint64_t count)
{
    SCCInput *input = (void *)(uintptr_t)job;
    SCCContext *ctx = input->format->priv_data;
    input->last = ff_subtitles_queue_insert(&ctx->q, input->caption, count, 0);
    if (!input->last) {
        input->error = AVERROR(ENOMEM);
        return false;
    }
    input->last->pos = (int64_t)pos;
    input->last->pts = (int64_t)stamp;
    return true;
}

bool ff_vive_scc_duration(uint64_t job, uint64_t span)
{
    SCCInput *input = (void *)(uintptr_t)job;
    input->last->duration = (int64_t)span;
    return true;
}

bool ff_vive_scc_finalize(uint64_t job)
{
    SCCInput *input = (void *)(uintptr_t)job;
    SCCContext *ctx = input->format->priv_data;
    ff_subtitles_queue_finalize(input->format, &ctx->q);
    return true;
}

static int scc_read_header(AVFormatContext *format)
{
    SCCInput input = { .format = format, .error = AVERROR_INVALIDDATA };
    return vive_scc_read_header((uintptr_t)&input) ? 0 : input.error;
}
