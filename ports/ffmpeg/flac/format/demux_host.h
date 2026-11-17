/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's AVIO, stream, parser and metadata services for the raw FLAC input. */
#include "demux_abi.h"

typedef struct FlacInput {
    AVFormatContext *s;
    AVStream *st;
    AVCodecParserContext *parser;
    uint8_t *block;
    int size, error;
} FlacInput;

static inline FlacInput *flac_input(uint64_t job) { return (FlacInput *)(uintptr_t)job; }
static inline FLACDecContext *flac_state(uint64_t job) { return flac_input(job)->s->priv_data; }
static bool flac_input_error(FlacInput *r, int error) { r->error = error; return false; }

bool ff_vfd_stream_new(uint64_t job)
{
    FlacInput *r = flac_input(job);
    r->st = avformat_new_stream(r->s, NULL);
    if (!r->st)
        return flac_input_error(r, AVERROR(ENOMEM));
    r->st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    r->st->codecpar->codec_id = AV_CODEC_ID_FLAC;
    ffstream(r->st)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool ff_vfd_rate(uint64_t job, uint64_t rate)
{ avpriv_set_pts_info(flac_input(job)->st, 64, 1, rate); return true; }
bool ff_vfd_duration(uint64_t job, uint64_t samples)
{ flac_input(job)->st->duration = samples; return true; }
bool ff_vfd_marker(uint64_t job, uint64_t *v)
{ *v = avio_rl32(flac_input(job)->s->pb); return true; }
bool ff_vfd_eof(uint64_t job, uint64_t *v)
{ *v = avio_feof(flac_input(job)->s->pb); return true; }
bool ff_vfd_skip(uint64_t job, uint64_t n, uint64_t *v)
{ *v = avio_skip(flac_input(job)->s->pb, (int64_t)n); return true; }
bool ff_vfd_seek_to(uint64_t job, uint64_t pos, uint64_t *v)
{ *v = avio_seek(flac_input(job)->s->pb, (int64_t)pos, SEEK_SET); return true; }
bool ff_vfd_tell(uint64_t job, uint64_t *pos)
{ *pos = avio_tell(flac_input(job)->s->pb); return true; }
bool ff_vfd_set_error(uint64_t job, uint64_t ret)
{ flac_input(job)->error = (int)ret; return true; }

bool ff_vfd_header_word(uint64_t job, uint64_t *header)
{
    FlacInput *r = flac_input(job);
    uint8_t buf[4];
    int ret = avio_read(r->s->pb, buf, sizeof(buf));
    if (ret != sizeof(buf))
        return flac_input_error(r, ret < 0 ? ret : AVERROR_EOF);
    *header = AV_RB32(buf);
    return true;
}

bool ff_vfd_read_block(uint64_t job, uint64_t size)
{
    FlacInput *r = flac_input(job);
    int ret;
    r->size = size;
    r->block = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!r->block)
        return flac_input_error(r, AVERROR(ENOMEM));
    ret = ffio_read_size(r->s->pb, r->block, size);
    return ret < 0 ? flac_input_error(r, ret) : true;
}

bool ff_vfd_apply_block(uint64_t job, uint64_t kind, uint64_t found, uint64_t *next)
{
    FlacInput *r = flac_input(job);
    return vive_flac_demux_block(job, r->block, r->size, kind, found, next);
}
bool ff_vfd_release_block(uint64_t job) { av_freep(&flac_input(job)->block); return true; }
bool ff_vfd_keep_info(uint64_t job)
{
    FlacInput *r = flac_input(job);
    r->st->codecpar->extradata = r->block;
    r->st->codecpar->extradata_size = r->size;
    r->block = NULL;
    return true;
}

bool ff_vfd_chapter(uint64_t job, uint64_t track, uint64_t start, const uint8_t *isrc, size_t len)
{
    FlacInput *r = flac_input(job);
    char title[13];
    memcpy(title, isrc, 12);
    title[12] = 0;
    avpriv_new_chapter(r->s, track, r->st->time_base, start, AV_NOPTS_VALUE, title);
    return true;
}
bool ff_vfd_picture(uint64_t job)
{
    FlacInput *r = flac_input(job);
    int ret = ff_flac_parse_picture(r->s, &r->block, r->size, 1);
    if (ret < 0) {
        av_log(r->s, AV_LOG_ERROR, "Error parsing attached picture.\n");
        return flac_input_error(r, ret);
    }
    return true;
}
bool ff_vfd_comments(uint64_t job, uint64_t *ret)
{
    FlacInput *r = flac_input(job);
    *ret = ff_vorbis_comment(r->s, &r->s->metadata, r->block, r->size, 1);
    return true;
}
bool ff_vfd_updated(uint64_t job) { flac_input(job)->s->event_flags |= AVFMT_EVENT_FLAG_METADATA_UPDATED; return true; }
bool ff_vfd_channel_mask(uint64_t job, uint64_t *present, uint64_t *value)
{
    const AVDictionaryEntry *e = av_dict_get(flac_input(job)->s->metadata, "WAVEFORMATEXTENSIBLE_CHANNEL_MASK", NULL, 0);
    *present = !!e;
    *value = e ? strtol(e->value, NULL, 0) : 0;
    return true;
}
bool ff_vfd_install_mask(uint64_t job, uint64_t mask)
{
    FlacInput *r = flac_input(job);
    av_channel_layout_from_mask(&r->st->codecpar->ch_layout, mask);
    av_dict_set(&r->s->metadata, "WAVEFORMATEXTENSIBLE_CHANNEL_MASK", NULL, 0);
    return true;
}
bool ff_vfd_warning(uint64_t job, uint64_t which)
{
    av_log(flac_input(job)->s, AV_LOG_WARNING, "%s", which == 1 ? "error parsing VorbisComment metadata\n" :
           "Invalid value of WAVEFORMATEXTENSIBLE_CHANNEL_MASK\n");
    return true;
}
bool ff_vfd_replaygain(uint64_t job)
{
    FlacInput *r = flac_input(job);
    int ret = ff_replaygain_export(r->st, r->s->metadata);
    return ret < 0 ? flac_input_error(r, ret) : true;
}
bool ff_vfd_mark_table(uint64_t job, uint64_t *fast)
{
    flac_state(job)->found_seektable = 1;
    *fast = !!(flac_input(job)->s->flags & AVFMT_FLAG_FAST_SEEK);
    return true;
}
bool ff_vfd_seek_flags(uint64_t job, uint64_t *found, uint64_t *fast)
{
    *found = flac_state(job)->found_seektable;
    *fast = !!(flac_input(job)->s->flags & AVFMT_FLAG_FAST_SEEK);
    return true;
}
bool ff_vfd_add_index(uint64_t job, uint64_t pos, uint64_t stamp)
{ av_add_index_entry(flac_input(job)->st, pos, stamp, 0, 0, AVINDEX_KEYFRAME); return true; }
bool ff_vfd_index_count(uint64_t job, uint64_t *n)
{ *n = ffstream(flac_input(job)->st)->nb_index_entries; return true; }
bool ff_vfd_get_position(uint64_t job, uint64_t i, uint64_t *pos)
{ *pos = ffstream(flac_input(job)->st)->index_entries[i].pos; return true; }
bool ff_vfd_set_position(uint64_t job, uint64_t i, uint64_t pos)
{ ffstream(flac_input(job)->st)->index_entries[i].pos = pos; return true; }
bool ff_vfd_find_index(uint64_t job, uint64_t stamp, uint64_t flags, uint64_t *i)
{ *i = av_index_search_timestamp(flac_input(job)->st, stamp, flags); return true; }
bool ff_vfd_has_context(uint64_t job, uint64_t *v)
{ *v = !!flac_state(job)->parser_dec; return true; }
bool ff_vfd_new_context(uint64_t job, uint64_t *v)
{ *v = !!(flac_state(job)->parser_dec = avcodec_alloc_context3(NULL)); return true; }
bool ff_vfd_copy_params(uint64_t job, uint64_t *ret)
{ *ret = avcodec_parameters_to_context(flac_state(job)->parser_dec, flac_input(job)->st->codecpar); return true; }
bool ff_vfd_new_parser(uint64_t job, uint64_t *v)
{
    FlacInput *r = flac_input(job);
    r->parser = av_parser_init(r->st->codecpar->codec_id);
    *v = !!r->parser;
    if (r->parser)
        r->parser->flags |= PARSER_FLAG_USE_CODEC_TS;
    return true;
}
bool ff_vfd_read_packet(uint64_t job, uint64_t *ret, uint64_t *again)
{
    FlacInput *r = flac_input(job);
    int status = ff_raw_read_partial_packet(r->s, ffformatcontext(r->s)->parse_pkt);
    *ret = status;
    *again = status == AVERROR(EAGAIN);
    return true;
}
bool ff_vfd_unref(uint64_t job) { av_packet_unref(ffformatcontext(flac_input(job)->s)->parse_pkt); return true; }
bool ff_vfd_parse_packet(uint64_t job, uint64_t position, uint64_t *size, uint64_t *stamp, uint64_t *next)
{
    FlacInput *r = flac_input(job);
    AVPacket *pkt = ffformatcontext(r->s)->parse_pkt;
    uint8_t *data;
    int len;
    av_parser_parse2(r->parser, flac_state(job)->parser_dec, &data, &len, pkt->data, pkt->size,
                     pkt->pts, pkt->dts, position);
    *size = len;
    *stamp = r->parser->pts;
    *next = r->parser->next_frame_offset;
    return true;
}
bool ff_vfd_close_parser(uint64_t job) { av_parser_close(flac_input(job)->parser); return true; }
bool ff_vfd_close_context(uint64_t job) { avcodec_free_context(&flac_state(job)->parser_dec); return true; }

static int flac_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_flac_demux_probe(p->buf, (size_t)p->buf_size + AVPROBE_PADDING_SIZE, p->buf_size, &score) ? score : 0;
}
static int flac_read_header(AVFormatContext *s)
{
    FlacInput r = { .s = s, .error = AVERROR_INVALIDDATA };
    bool ok = vive_flac_demux_read_header((uintptr_t)&r);
    av_free(r.block);
    return ok ? 0 : r.error;
}
static int flac_seek(AVFormatContext *s, int stream_index, int64_t stamp, int flags)
{
    FlacInput r = { .s = s, .st = s->streams[0] };
    uint64_t result;
    return vive_flac_demux_seek((uintptr_t)&r, stamp, flags, &result) ? (int)result : -1;
}
static int64_t flac_read_timestamp(AVFormatContext *s, int stream_index, int64_t *ppos, int64_t pos_limit)
{
    FlacInput r = { .s = s, .st = s->streams[stream_index] };
    uint64_t pts, pos;
    if (!vive_flac_demux_read_timestamp((uintptr_t)&r, *ppos, &pts, &pos))
        return AV_NOPTS_VALUE;
    *ppos = pos;
    return pts;
}
static int flac_close(AVFormatContext *s)
{
    FlacInput r = { .s = s };
    vive_flac_demux_close((uintptr_t)&r);
    return 0;
}
