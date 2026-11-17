/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg WSD demuxer, copyright 2014 Peter Ross. */
#include "wsd_exports.h"

typedef struct {
    AVFormatContext *format;
    AVIOContext *io;
    AVStream *stream;
    uint8_t *text;
} WSDJob;

static inline WSDJob *job(uint64_t handle)
{
    return (WSDJob *)(uintptr_t)handle;
}

bool ff_vive_wsd_field(uint64_t h, uint64_t width, uint64_t *value)
{
    AVIOContext *io = job(h)->io;
    *value = width == 1 ? avio_r8(io) : avio_rb32(io);
    return true;
}

bool ff_vive_wsd_skip(uint64_t h, uint64_t n)
{
    avio_skip(job(h)->io, n);
    return true;
}

bool ff_vive_wsd_seek(uint64_t h, uint64_t pos, uint64_t *status)
{
    *status = avio_seek(job(h)->io, pos, SEEK_SET);
    return true;
}

bool ff_vive_wsd_stream(uint64_t h, uint64_t *status)
{
    WSDJob *j = job(h);
    j->stream = avformat_new_stream(j->format, NULL);
    *status = j->stream ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_wsd_report(uint64_t h, uint64_t reason, uint64_t value)
{
    AVFormatContext *s = job(h)->format;
    switch (reason) {
    case 0: av_log(s, AV_LOG_DEBUG, "version: %i.%i\n", (int)value >> 4, (int)value & 15); break;
    case 1: avpriv_request_sample(s, "Rr-middle"); break;
    case 2: avpriv_request_sample(s, "Lr-middle"); break;
    case 3: av_log(s, AV_LOG_WARNING, "reserved channel assignment\n"); break;
    case 4: avpriv_request_sample(s, "emphasis"); break;
    }
    return true;
}

bool ff_vive_wsd_timecode(uint64_t h, uint64_t value)
{
    char time[AV_TIMECODE_STR_SIZE];
    av_timecode_make_smpte_tc_string2(time, (AVRational){1,1}, value, 1, 1);
    av_dict_set(&job(h)->format->metadata, "playback_time", time, 0);
    return true;
}

bool ff_vive_wsd_audio(uint64_t h)
{
    AVCodecParameters *par = job(h)->stream->codecpar;
    par->codec_type = AVMEDIA_TYPE_AUDIO;
    par->codec_id = AV_CODEC_ID_DSD_MSBF;
    return true;
}

bool ff_vive_wsd_rate(uint64_t h, uint64_t rate)
{
    job(h)->stream->codecpar->sample_rate = rate;
    return true;
}

bool ff_vive_wsd_current_rate(uint64_t h, uint64_t *rate)
{
    *rate = (int64_t)job(h)->stream->codecpar->sample_rate;
    return true;
}

bool ff_vive_wsd_dimensions(uint64_t h, uint64_t channels, uint64_t bitrate)
{
    AVCodecParameters *par = job(h)->stream->codecpar;
    par->ch_layout.nb_channels = channels;
    par->bit_rate = bitrate;
    return true;
}

bool ff_vive_wsd_layout(uint64_t h, uint64_t mask)
{
    av_channel_layout_from_mask(&job(h)->stream->codecpar->ch_layout, mask);
    return true;
}

bool ff_vive_wsd_text_new(uint64_t h, uint64_t n, uint64_t *present)
{
    WSDJob *j = job(h);
    j->text = av_malloc(n);
    *present = j->text != NULL;
    return true;
}

bool ff_vive_wsd_text_read(uint64_t h, uint64_t n, uint64_t *status)
{
    WSDJob *j = job(h);
    *status = (int64_t)ffio_read_size(j->format->pb, j->text, (int)n);
    return true;
}

bool ff_vive_wsd_text_nonblank(uint64_t h, uint64_t n, uint64_t *keep)
{
    return vive_wsd_text(job(h)->text, n + 1, n, keep);
}

bool ff_vive_wsd_text_commit(uint64_t h, uint64_t tag)
{
    static const char *const keys[] = {
        "title", "composer", "song_writer", "artist", "album", "genre", "date", "location", "comment", "user"
    };
    WSDJob *j = job(h);
    av_dict_set(&j->format->metadata, keys[tag], (char *)j->text, AV_DICT_DONT_STRDUP_VAL);
    j->text = NULL;
    return true;
}

bool ff_vive_wsd_text_free(uint64_t h)
{
    av_freep(&job(h)->text);
    return true;
}

static int wsd_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_wsd_probe(p->buf, p->buf_size, AVPROBE_SCORE_MAX, &score) ? (int)score : 0;
}

static int wsd_read_header(AVFormatContext *s)
{
    WSDJob j = { .format = s, .io = s->pb };
    uint64_t status;
    return vive_wsd_header((uintptr_t)&j, (int64_t)AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
