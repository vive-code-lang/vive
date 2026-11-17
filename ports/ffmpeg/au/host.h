/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"
#include "tables.h"
#include "libavutil/avstring.h"
#include "libavformat/rawenc.h"

typedef struct AuMuxContext {
    uint32_t header_size;
} AuMuxContext;

typedef struct AuJob {
    AVFormatContext *format;
    AVBPrint annotation;
    char *key, *value;
    const AVDictionaryEntry *entry;
} AuJob;

static AuJob *au_job(uint64_t handle) { return (AuJob *)(uintptr_t)handle; }

bool ff_vive_au_get32(uint64_t job, uint64_t *number)
{
    *number = avio_rb32(au_job(job)->format->pb);
    return true;
}

bool ff_vive_au_get8(uint64_t job, uint64_t *number)
{
    *number = avio_r8(au_job(job)->format->pb);
    return true;
}

bool ff_vive_au_input_end(uint64_t job, uint64_t *eof)
{
    *eof = !!avio_feof(au_job(job)->format->pb);
    return true;
}

bool ff_vive_au_note_start(uint64_t job, uint64_t initial, uint64_t maximum)
{
    av_bprint_init(&au_job(job)->annotation, initial, maximum);
    return true;
}

bool ff_vive_au_note_chars(uint64_t job, uint64_t byte, uint64_t count)
{
    av_bprint_chars(&au_job(job)->annotation, (char)byte, count);
    return true;
}

bool ff_vive_au_note_finish(uint64_t job, uint64_t value, uint64_t *status)
{
    AuJob *au = au_job(job);
    *status = av_bprint_finalize(&au->annotation, value ? &au->value : &au->key);
    return true;
}

bool ff_vive_au_note_close(uint64_t job)
{
    av_bprint_finalize(&au_job(job)->annotation, NULL);
    return true;
}

bool ff_vive_au_note_free(uint64_t job)
{
    AuJob *au = au_job(job);
    av_freep(&au->key);
    av_freep(&au->value);
    return true;
}

bool ff_vive_au_note_matches(uint64_t job, uint64_t key, uint64_t *matches)
{
    *matches = !av_strcasecmp(au_job(job)->key, au_keys[key][0]);
    return true;
}

bool ff_vive_au_note_store(uint64_t job, uint64_t key)
{
    AuJob *au = au_job(job);
    av_dict_set(&au->format->metadata, au_keys[key][0], au->value, AV_DICT_DONT_STRDUP_VAL);
    au->value = NULL;
    return true;
}

bool ff_vive_au_report(uint64_t job, uint64_t reason, uint64_t value)
{
    AVFormatContext *s = au_job(job)->format;
    switch (reason) {
    case 0: av_log(s, AV_LOG_ERROR, "Memory error while parsing AU metadata.\n"); break;
    case 1: av_log(s, AV_LOG_ERROR, "Invalid negative data size '%d' found\n", (int32_t)value); break;
    case 2: avpriv_request_sample(s, "unknown or unsupported codec tag: %u", (unsigned)value); break;
    case 3: avpriv_request_sample(s, "Unknown bits per sample"); break;
    case 4: av_log(s, AV_LOG_ERROR, "Invalid number of channels %u\n", (unsigned)value); break;
    case 5: av_log(s, AV_LOG_ERROR, "Invalid sample rate: %u\n", (unsigned)value); break;
    case 6: av_log(s, AV_LOG_ERROR, "unsupported codec\n"); break;
    }
    return true;
}

bool ff_vive_au_codec_bits(uint64_t codec, uint64_t *bits)
{
    *bits = av_get_bits_per_sample(codec);
    return true;
}

bool ff_vive_au_new_audio(uint64_t job, uint64_t tag, uint64_t codec, uint64_t hz,
                          uint64_t channels, uint64_t bits, uint64_t align, uint64_t bitrate,
                          uint64_t duration, uint64_t *made)
{
    AVStream *st = avformat_new_stream(au_job(job)->format, NULL);
    *made = !!st;
    if (!st)
        return true;
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_tag = tag;
    st->codecpar->codec_id = codec;
    st->codecpar->sample_rate = hz;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->bits_per_coded_sample = bits;
    st->codecpar->block_align = align;
    st->codecpar->bit_rate = bitrate;
    st->duration = duration;
    st->start_time = 0;
    avpriv_set_pts_info(st, 64, 1, hz);
    return true;
}

bool ff_vive_au_output_fields(uint64_t job, uint64_t *codec, uint64_t *rate, uint64_t *channels)
{
    const AVCodecParameters *p = au_job(job)->format->streams[0]->codecpar;
    *codec = p->codec_id;
    *rate = p->sample_rate;
    *channels = p->ch_layout.nb_channels;
    return true;
}

bool ff_vive_au_output_tag(uint64_t job, uint64_t tag)
{
    au_job(job)->format->streams[0]->codecpar->codec_tag = tag;
    return true;
}

bool ff_vive_au_note_entry(uint64_t job, uint64_t key, uint64_t *present)
{
    AuJob *au = au_job(job);
    au->entry = av_dict_get(au->format->metadata, au_keys[key][1], NULL, 0);
    *present = !!au->entry;
    return true;
}

bool ff_vive_au_note_pair(uint64_t job, uint64_t key)
{
    AuJob *au = au_job(job);
    av_bprintf(&au->annotation, AU_PAIR_FORMAT, au_keys[key][1], au->entry->value);
    return true;
}

bool ff_vive_au_note_size(uint64_t job, uint64_t *size, uint64_t *complete)
{
    AVBPrint *text = &au_job(job)->annotation;
    *size = text->len;
    *complete = av_bprint_is_complete(text);
    return true;
}

bool ff_vive_au_save_header(uint64_t job, uint64_t size)
{
    AuMuxContext *au = au_job(job)->format->priv_data;
    au->header_size = size;
    return true;
}

bool ff_vive_au_put32(uint64_t job, uint64_t number)
{
    avio_wb32(au_job(job)->format->pb, (uint32_t)number);
    return true;
}

bool ff_vive_au_put_note(uint64_t job, uint64_t size)
{
    AuJob *au = au_job(job);
    avio_write(au->format->pb, au->annotation.str, size);
    return true;
}

bool ff_vive_au_position(uint64_t job, uint64_t *seekable, uint64_t *file_size, uint64_t *header)
{
    AVFormatContext *s = au_job(job)->format;
    AuMuxContext *au = s->priv_data;
    *file_size = avio_tell(s->pb);
    *seekable = s->pb->seekable & AVIO_SEEKABLE_NORMAL;
    *header = au->header_size;
    return true;
}

bool ff_vive_au_seek(uint64_t job, uint64_t offset)
{
    avio_seek(au_job(job)->format->pb, (int64_t)offset, SEEK_SET);
    return true;
}

#if CONFIG_AU_DEMUXER
static int au_probe(const AVProbeData *probe)
{
    uint64_t score;
    return probe->buf_size >= 0 && vive_au_probe(probe->buf, probe->buf_size, &score) ? score : 0;
}

static int au_read_header(AVFormatContext *s)
{
    AuJob au = { .format = s };
    uint64_t status;
    return vive_au_read_header((uintptr_t)&au, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                               AVERROR_EOF, AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
#endif

#if CONFIG_AU_MUXER
static int au_write_header(AVFormatContext *s)
{
    AuJob au = { .format = s };
    uint64_t status;
    return vive_au_write_header((uintptr_t)&au, AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int au_write_trailer(AVFormatContext *s)
{
    AuJob au = { .format = s };
    return vive_au_write_trailer((uintptr_t)&au) ? 0 : AVERROR_INVALIDDATA;
}
#endif
#include "formats.h"
