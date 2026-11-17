/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_containers.h>

typedef struct AACInput {
    AVFormatContext *s;
    AVStream *stream;
    AVPacket *pkt;
    AVDictionary *metadata;
    ID3v2ExtraMeta *extra;
} AACInput;
#define AAC_INPUT(name) ff_aacd_##name
#include <aac_container_stream.h>
#undef AAC_INPUT

static AACInput *aac_input(uint64_t h) { return (AACInput *)(uintptr_t)h; }

bool ff_aacd_position(uint64_t h, uint64_t *at)
{
    *at = avio_tell(aac_input(h)->s->pb);
    return true;
}

bool ff_aacd_octet(uint64_t h, uint64_t *value)
{
    *value = avio_r8(aac_input(h)->s->pb);
    return true;
}

bool ff_aacd_poll_eof(uint64_t h, uint64_t *eof)
{
    *eof = avio_feof(aac_input(h)->s->pb);
    return true;
}

bool ff_aacd_sticky_eof(uint64_t h, uint64_t *value)
{
    *value = aac_input(h)->s->pb->eof_reached;
    return true;
}

bool ff_aacd_rewind_sync(uint64_t h)
{
    avio_seek(aac_input(h)->s->pb, -2, SEEK_CUR);
    return true;
}

bool ff_aacd_get_header(uint64_t h, uint64_t *status, uint64_t *sync, uint64_t *length)
{
    AACInput *r = aac_input(h);
    int n = av_get_packet(r->s->pb, r->pkt, ADTS_HEADER_SIZE);
    *status = n;
    *sync = *length = 0;
    return n < ADTS_HEADER_SIZE || vive_aacd_frame(r->pkt->data, r->pkt->size, sync, length);
}

bool ff_aacd_append(uint64_t h, uint64_t size, uint64_t *status)
{
    AACInput *r = aac_input(h);
    *status = av_append_packet(r->s->pb, r->pkt, size);
    return true;
}

bool ff_aacd_tag_header(uint64_t h, uint64_t *matched, uint64_t *remaining)
{
    AVPacket *p = aac_input(h)->pkt;
    *matched = ff_id3v2_match(p->data, ID3v2_DEFAULT_MAGIC);
    *remaining = ff_id3v2_tag_len(p->data) - p->size;
    return true;
}

bool ff_aacd_read_dict(uint64_t h)
{
    AACInput *r = aac_input(h);
    FFIOContext io;
    ffio_init_read_context(&io, r->pkt->data, r->pkt->size);
    ff_id3v2_read_dict(&io.pub, &r->metadata, ID3v2_DEFAULT_MAGIC, &r->extra);
    return true;
}

bool ff_aacd_private_tags(uint64_t h, uint64_t *status, uint64_t *present)
{
    AACInput *r = aac_input(h);
    *status = ff_id3v2_parse_priv_dict(&r->metadata, r->extra);
    *present = r->metadata != NULL;
    return true;
}

bool ff_aacd_copy_tags(uint64_t h, uint64_t *status)
{
    AACInput *r = aac_input(h);
    *status = av_dict_copy(&r->s->metadata, r->metadata, 0);
    return true;
}

bool ff_aacd_metadata_changed(uint64_t h)
{
    aac_input(h)->s->event_flags |= AVFMT_EVENT_FLAG_METADATA_UPDATED;
    return true;
}

bool ff_aacd_clear_tags(uint64_t h)
{
    AACInput *r = aac_input(h);
    ff_id3v2_free_extra_meta(&r->extra);
    av_dict_free(&r->metadata);
    return true;
}

bool ff_aacd_release_packet(uint64_t h)
{
    av_packet_unref(aac_input(h)->pkt);
    return true;
}

bool ff_aacd_id3v1(uint64_t h)
{
    ff_id3v1_read(aac_input(h)->s);
    return true;
}

bool ff_aacd_seekable_empty(uint64_t h, uint64_t *yes)
{
    AVFormatContext *s = aac_input(h)->s;
    *yes = (s->pb->seekable & AVIO_SEEKABLE_NORMAL) && !av_dict_count(s->metadata);
    return true;
}

bool ff_aacd_ape(uint64_t h)
{
    ff_ape_parse_tag(aac_input(h)->s);
    return true;
}

bool ff_aacd_restore(uint64_t h, uint64_t at)
{
    avio_seek(aac_input(h)->s->pb, (int64_t)at, SEEK_SET);
    return true;
}

static int adts_aac_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_aacd_probe(p->buf, p->buf_size, AVPROBE_SCORE_EXTENSION, &score) ? (int)score : 0;
}

static int adts_aac_read_header(AVFormatContext *s)
{
    AACInput r = {.s = s};
    uint64_t result;
    return vive_aacd_header((uintptr_t)&r, s->probesize, AVERROR_EOF, AVERROR_INVALIDDATA,
                            AVERROR(ENOMEM), &result) ? (int)(int64_t)result : AVERROR_BUG;
}

static int adts_aac_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    AACInput r = {.s = s, .pkt = pkt};
    uint64_t result;
    return vive_aacd_packet((uintptr_t)&r, s->probesize, AVERROR_EOF, AVERROR_INVALIDDATA,
                            &result) ? (int)(int64_t)result : AVERROR_BUG;
}
