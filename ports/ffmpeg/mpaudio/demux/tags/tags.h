/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's MP3 demuxer, Copyright (c) 2003 Fabrice Bellard. */
#include "vive_mpa_demux_tag_api.h"
#include "vive_mpa_header_fields.h"

typedef struct ViveMpaTagJob {
    AVFormatContext *format;
    AVStream *stream;
} ViveMpaTagJob;

static ViveMpaTagJob *mpa_tag_job(uint64_t job)
{
    return (ViveMpaTagJob *)(uintptr_t)job;
}

static MP3DecContext *mpa_tag_private(uint64_t job)
{
    return mpa_tag_job(job)->format->priv_data;
}

static AVIOContext *mpa_tag_io(uint64_t job)
{
    return mpa_tag_job(job)->format->pb;
}

bool ff_vive_mpa_tag_begin(uint64_t job)
{
    ffio_init_checksum(mpa_tag_io(job), ff_crcA001_update, 0);
    return true;
}

#define MPA_TAG_READER(name, read)                                  \
    bool ff_vive_mpa_tag_##name(uint64_t job, uint64_t *value)      \
    {                                                               \
        *value = read(mpa_tag_io(job));                              \
        return true;                                                \
    }
MPA_TAG_READER(checksum, ffio_get_checksum)
MPA_TAG_READER(byte, avio_r8)
MPA_TAG_READER(word, avio_rb16)
MPA_TAG_READER(triple, avio_rb24)
MPA_TAG_READER(dword, avio_rb32)
MPA_TAG_READER(size, avio_size)
MPA_TAG_READER(tell, avio_tell)
#undef MPA_TAG_READER

bool ff_vive_mpa_tag_read(uint64_t job, uint8_t *dst, size_t size)
{
    avio_read(mpa_tag_io(job), dst, size);
    return true;
}

bool ff_vive_mpa_tag_skip(uint64_t job, uint64_t bytes)
{
    avio_skip(mpa_tag_io(job), bytes);
    return true;
}

bool ff_vive_mpa_tag_seek(uint64_t job, uint64_t pos)
{
    avio_seek(mpa_tag_io(job), pos, SEEK_SET);
    return true;
}

bool ff_vive_mpa_tag_scale(uint64_t value, uint64_t num, uint64_t den, uint64_t *result)
{
    *result = av_rescale(value, num, den);
    return true;
}

bool ff_vive_mpa_tag_ticks(uint64_t job, uint64_t value, uint64_t num, uint64_t den, uint64_t *ticks)
{
    *ticks = av_rescale_q(value, (AVRational){num, den}, mpa_tag_job(job)->stream->time_base);
    return true;
}

bool ff_vive_mpa_tag_index(uint64_t job, uint64_t pos, uint64_t ticks)
{
    av_add_index_entry(mpa_tag_job(job)->format->streams[0], pos, ticks, 0, 0, AVINDEX_KEYFRAME);
    return true;
}

bool ff_vive_mpa_tag_toc_option(uint64_t job, uint64_t *use, uint64_t *fast)
{
    *use = mpa_tag_private(job)->usetoc;
    *fast = mpa_tag_job(job)->format->flags & AVFMT_FLAG_FAST_SEEK;
    return true;
}

bool ff_vive_mpa_tag_has_toc(uint64_t job)
{
    mpa_tag_private(job)->xing_toc = 1;
    return true;
}

bool ff_vive_mpa_tag_cbr(uint64_t job, uint64_t cbr)
{
    mpa_tag_private(job)->is_cbr = cbr;
    return true;
}

bool ff_vive_mpa_tag_counts(uint64_t job, uint64_t frames, uint64_t bytes)
{
    MP3DecContext *mp3 = mpa_tag_private(job);
    mp3->frames = frames;
    mp3->header_filesize = bytes;
    return true;
}

bool ff_vive_mpa_tag_frame_duration(uint64_t job, uint64_t duration)
{
    mpa_tag_private(job)->frame_duration = duration;
    return true;
}

bool ff_vive_mpa_tag_delay(uint64_t job, uint64_t lead, uint64_t tail, uint64_t skip)
{
    MP3DecContext *mp3 = mpa_tag_private(job);
    mp3->start_pad = lead;
    mp3->end_pad = tail;
    ffstream(mpa_tag_job(job)->stream)->start_skip_samples = skip;
    return true;
}

bool ff_vive_mpa_tag_discard(uint64_t job, uint64_t first, uint64_t last)
{
    FFStream *sti = ffstream(mpa_tag_job(job)->stream);
    sti->first_discard_sample = first;
    sti->last_discard_sample = last;
    return true;
}

bool ff_vive_mpa_tag_start_time(uint64_t job, uint64_t *start)
{
    *start = mpa_tag_job(job)->stream->start_time;
    return true;
}

bool ff_vive_mpa_tag_start(uint64_t job, uint64_t start)
{
    mpa_tag_job(job)->stream->start_time = start;
    return true;
}

bool ff_vive_mpa_tag_warn(uint64_t job, uint64_t reason)
{
    static const char *const warnings[] = {
        "Cannot determine file size, skipping TOC table.\n",
        "invalid concatenated file detected - using bitrate for duration\n",
        "filesize and duration do not match (growing file?)\n",
    };
    av_log(mpa_tag_job(job)->format, AV_LOG_WARNING, "%s", warnings[reason]);
    return true;
}

bool ff_vive_mpa_tag_log_delay(uint64_t job, uint64_t lead, uint64_t tail)
{
    av_log(mpa_tag_job(job)->format, AV_LOG_DEBUG, "pad %d %d\n", (int)lead, (int)tail);
    return true;
}

bool ff_vive_mpa_tag_metadata(uint64_t job, uint64_t track, uint64_t peak, uint64_t album,
                              const uint8_t *version, size_t size)
{
    AVStream *st = mpa_tag_job(job)->stream;
    ff_replaygain_export_raw(st, track, peak, album, 0);
    av_dict_set(&st->metadata, "encoder", (const char *)version, 0);
    return true;
}

bool ff_vive_mpa_tag_padding(uint64_t job, uint64_t *lead, uint64_t *tail)
{
    MP3DecContext *mp3 = mpa_tag_private(job);
    *lead = mp3->start_pad;
    *tail = mp3->end_pad;
    return true;
}

bool ff_vive_mpa_tag_duration(uint64_t job, uint64_t duration)
{
    mpa_tag_job(job)->stream->duration = duration;
    return true;
}

bool ff_vive_mpa_tag_bitrate(uint64_t job, uint64_t bitrate)
{
    mpa_tag_job(job)->stream->codecpar->bit_rate = bitrate;
    return true;
}

static int mp3_parse_vbr_tags(AVFormatContext *s, AVStream *st, int64_t base)
{
    ViveMpaTagJob job = { s, st };
    ViveMpaFields fields;
    uint8_t version[10] = {0};
    uint64_t status;
    if (!vive_mpa_demux_vbr_tags(VIVE_MPA_HEADER_OBSERVER, (uintptr_t)&job, base, (uint8_t *)&fields, sizeof(fields),
                                 version, sizeof(version), &status))
        return AVERROR_EXTERNAL;
    return (int)status;
}
