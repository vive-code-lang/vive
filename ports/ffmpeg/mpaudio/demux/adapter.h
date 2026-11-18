/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "demux_api.h"
#include "vive_mpa_header_fields.h"

static int mp3_parse_vbr_tags(AVFormatContext *s, AVStream *st, int64_t base);

typedef struct MpaDemuxIO {
    AVFormatContext *format;
    AVPacket *packet;
} MpaDemuxIO;

static AVFormatContext *mpa_format(uint64_t raw)
{
    return ((MpaDemuxIO *)(uintptr_t)raw)->format;
}

bool ff_vive_mpa_demux_start(uint64_t raw, uint64_t time_base, uint64_t *status,
                             uint64_t *origin, uint64_t *tags, uint64_t *seekable)
{
    AVFormatContext *s = mpa_format(raw);
    FFFormatContext *si = ffformatcontext(s);
    s->metadata = si->id3v2_meta;
    si->id3v2_meta = NULL;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) {
        *status = AVERROR(ENOMEM);
        *origin = *tags = *seekable = 0;
        return true;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_MP3;
    ffstream(st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    st->start_time = 0;
    avpriv_set_pts_info(st, 64, 1, time_base);
    ffiocontext(s->pb)->maxsize = -1;
    *origin = avio_tell(s->pb);
    *tags = av_dict_count(s->metadata);
    *seekable = !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL);
    *status = 0;
    return true;
}

bool ff_vive_mpa_demux_id3v1(uint64_t raw)
{
    ff_id3v1_read(mpa_format(raw));
    return true;
}

bool ff_vive_mpa_demux_filesize(uint64_t raw, uint64_t *size)
{
    *size = avio_size(mpa_format(raw)->pb);
    return true;
}

bool ff_vive_mpa_demux_remember_size(uint64_t raw, uint64_t size)
{
    ((MP3DecContext *)mpa_format(raw)->priv_data)->filesize = size;
    return true;
}

bool ff_vive_mpa_demux_tags(uint64_t raw, uint64_t origin, uint64_t *status)
{
    AVFormatContext *s = mpa_format(raw);
    *status = mp3_parse_vbr_tags(s, s->streams[0], origin);
    return true;
}

bool ff_vive_mpa_demux_gain(uint64_t raw, uint64_t *status)
{
    AVFormatContext *s = mpa_format(raw);
    *status = ff_replaygain_export(s->streams[0], s->metadata);
    return true;
}

bool ff_vive_mpa_demux_seekback(uint64_t raw, uint64_t bytes, uint64_t *status)
{
    *status = ffio_ensure_seekback(mpa_format(raw)->pb, bytes);
    return true;
}

bool ff_vive_mpa_demux_tell(uint64_t raw, uint64_t *at)
{
    *at = avio_tell(mpa_format(raw)->pb);
    return true;
}

bool ff_vive_mpa_demux_jump(uint64_t raw, uint64_t pos, uint64_t *at)
{
    *at = avio_seek(mpa_format(raw)->pb, pos, SEEK_SET);
    return true;
}

bool ff_vive_mpa_demux_word(uint64_t raw, uint64_t *count, uint64_t *word)
{
    uint8_t buf[4];
    int n = avio_read(mpa_format(raw)->pb, buf, sizeof(buf));
    *count = n;
    *word = n == sizeof(buf) ? AV_RB32(buf) : 0;
    return true;
}

bool ff_vive_mpa_demux_log(uint64_t raw, uint64_t kind, uint64_t arg, uint64_t base)
{
    AVFormatContext *s = mpa_format(raw);
    switch (kind) {
    case 0: av_log(s, AV_LOG_ERROR, "Failed to find two consecutive MPEG audio frames.\n"); break;
    case 1: av_log(s, arg ? AV_LOG_INFO : AV_LOG_VERBOSE, "Skipping %d bytes of junk at %"PRId64".\n", (int)arg, (int64_t)base); break;
    case 2: av_log(s, AV_LOG_ERROR, "Could not seek to %"PRId64".\n", (int64_t)arg); break;
    case 3: av_log(s, AV_LOG_WARNING, "Using MP3 TOC to seek; may be imprecise.\n"); break;
    case 4: av_log(s, AV_LOG_WARNING, "Using scaling to seek VBR MP3; may be imprecise.\n"); break;
    }
    return true;
}

bool ff_vive_mpa_demux_indices(uint64_t raw, uint64_t *count)
{
    *count = ffstream(mpa_format(raw)->streams[0])->nb_index_entries;
    return true;
}

bool ff_vive_mpa_demux_offset(uint64_t raw, uint64_t i, uint64_t base)
{
    ffstream(mpa_format(raw)->streams[0])->index_entries[i].pos += base;
    return true;
}

bool ff_vive_mpa_demux_packet(uint64_t raw, uint64_t size, uint64_t *status)
{
    MpaDemuxIO *job = (MpaDemuxIO *)(uintptr_t)raw;
    int n = av_get_packet(job->format->pb, job->packet, size);
    if (n > 0) {
        job->packet->flags &= ~AV_PKT_FLAG_CORRUPT;
        job->packet->stream_index = 0;
    }
    *status = n;
    return true;
}

bool ff_vive_mpa_demux_index(uint64_t raw, uint64_t stamp, uint64_t flags, uint64_t *status,
                             uint64_t *pos, uint64_t *time)
{
    AVStream *st = mpa_format(raw)->streams[0];
    int i = av_index_search_timestamp(st, stamp, flags);
    *status = i;
    *pos = i < 0 ? 0 : ffstream(st)->index_entries[i].pos;
    *time = i < 0 ? 0 : ffstream(st)->index_entries[i].timestamp;
    return true;
}

bool ff_vive_mpa_demux_scale(uint64_t v, uint64_t n, uint64_t d, uint64_t *result)
{
    *result = av_rescale(v, n, d);
    return true;
}

bool ff_vive_mpa_demux_dts(uint64_t raw, uint64_t stamp)
{
    AVFormatContext *s = mpa_format(raw);
    avpriv_update_cur_dts(s, s->streams[0], stamp);
    return true;
}

static int mp3_read_probe(const AVProbeData *p)
{
    ViveMpaFields fields;
    uint64_t score;
    return vive_mpa_demux_probe(VIVE_MPA_HEADER_OBSERVER, p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, (uint8_t *)&fields,
                                sizeof(fields), p->buf_size, AVPROBE_SCORE_EXTENSION, PROBE_BUF_MAX, &score) ? (int)score : 0;
}

static int mp3_read_header(AVFormatContext *s)
{
    MpaDemuxIO job = { s, NULL };
    ViveMpaFields fields;
    uint64_t status;
    return vive_mpa_demux_open(VIVE_MPA_HEADER_OBSERVER, (uintptr_t)&job, (uint8_t *)&fields, sizeof(fields), &status) ? (int)status : AVERROR_EXTERNAL;
}

static int mp3_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    MpaDemuxIO job = { s, pkt };
    MP3DecContext *mp3 = s->priv_data;
    uint64_t status;
    return vive_mpa_demux_packet((uintptr_t)&job, mp3->filesize, avio_tell(s->pb), &status) ? (int)status : AVERROR_EXTERNAL;
}

static int mp3_seek(AVFormatContext *s, int stream, int64_t stamp, int flags)
{
    MpaDemuxIO job = { s, NULL };
    MP3DecContext *m = s->priv_data;
    ViveMpaFields fields;
    uint64_t status;
    return vive_mpa_demux_seek(VIVE_MPA_HEADER_OBSERVER, (uintptr_t)&job, stamp, flags, !!(flags & AVSEEK_FLAG_BACKWARD),
                               !!(s->flags & AVFMT_FLAG_FAST_SEEK), m->xing_toc, m->usetoc, m->is_cbr,
                               s->streams[0]->duration, m->header_filesize, ffformatcontext(s)->data_offset,
                               m->frames, m->frame_duration, (uint8_t *)&fields, sizeof(fields), &status) ? (int)status : AVERROR_EXTERNAL;
}
