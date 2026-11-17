/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "headers_abi.h"

typedef struct ViveOggComments {
    FFIOContext io;
    AVDictionary **metadata;
    AVChapter **chapters;
    unsigned nb_chapters;
    const char *vendor;
    uint8_t *buffer;
} ViveOggComments;

static ViveOggComments *oh_comments(uint64_t job)
{
    return (ViveOggComments *)(uintptr_t)job;
}

bool ff_vive_oh_convert(uint64_t job)
{
    ff_metadata_conv(oh_comments(job)->metadata, ff_vorbiscomment_metadata_conv, NULL);
    return true;
}

bool ff_vive_oh_measure(uint64_t job, uint64_t *size)
{
    ViveOggComments *c = oh_comments(job);
    *size = (int64_t)ff_vorbiscomment_length(*c->metadata, c->vendor, c->chapters, c->nb_chapters);
    return true;
}

bool ff_vive_oh_open_comments(uint64_t job, uint64_t size, uint64_t offset, uint64_t *ok)
{
    ViveOggComments *c = oh_comments(job);
    c->buffer = av_mallocz(size);
    *ok = c->buffer != NULL;
    if (*ok)
        ffio_init_write_context(&c->io, c->buffer + offset, size - offset);
    return true;
}

bool ff_vive_oh_write_comments(uint64_t job)
{
    ViveOggComments *c = oh_comments(job);
    ff_vorbiscomment_write(&c->io.pub, *c->metadata, c->vendor, c->chapters, c->nb_chapters);
    return true;
}

bool ff_vive_oh_framing(uint64_t job)
{
    avio_w8(&oh_comments(job)->io.pub, 1);
    return true;
}

static uint8_t *ogg_write_vorbiscomment(int64_t offset, int bitexact, int *header_len,
                                        AVDictionary **m, int framing, AVChapter **chapters,
                                        unsigned nb_chapters)
{
    ViveOggComments c = { .metadata = m, .chapters = chapters, .nb_chapters = nb_chapters,
                          .vendor = bitexact ? "ffmpeg" : LIBAVFORMAT_IDENT };
    uint64_t size;
    if (!vive_ogg_mux_header_comment((uintptr_t)&c, offset, framing, &size) || !size)
        return NULL;
    *header_len = size;
    return c.buffer;
}

typedef struct ViveOggHeader {
    OGGStreamContext *out;
    AVCodecParameters *par;
    AVDictionary **metadata;
    AVChapter **chapters;
    unsigned nb_chapters;
    int bitexact;
    AVFormatContext *format;
    AVStream *stream;
} ViveOggHeader;

static ViveOggHeader *oh_header(uint64_t job)
{
    return (ViveOggHeader *)(uintptr_t)job;
}

bool ff_vive_oh_reserve(uint64_t job, uint64_t size, uint64_t *ok)
{
    uint8_t *p = av_mallocz(size);
    oh_header(job)->out->header[0] = p;
    *ok = p != NULL;
    return true;
}

bool ff_vive_oh_length(uint64_t job, uint64_t size)
{
    oh_header(job)->out->header_len[0] = size;
    return true;
}

bool ff_vive_oh_fields(uint64_t job, uint64_t *num, uint64_t *den, uint64_t *tags)
{
    ViveOggHeader *h = oh_header(job);
    *num = (int64_t)h->stream->r_frame_rate.num;
    *den = (int64_t)h->stream->r_frame_rate.den;
    *tags = av_dict_count(*h->metadata);
    return true;
}

bool ff_vive_oh_set_time_base(uint64_t job)
{
    ViveOggHeader *h = oh_header(job);
    AVStream *st = h->stream;
    av_log(h->format, AV_LOG_DEBUG, "Changing time base from %d/%d to %d/%d\n", st->time_base.num,
           st->time_base.den, st->r_frame_rate.den, st->r_frame_rate.num);
    avpriv_set_pts_info(st, 64, st->r_frame_rate.den, st->r_frame_rate.num);
    return true;
}

bool ff_vive_oh_ident(uint64_t job, uint64_t kind)
{
    ViveOggHeader *h = oh_header(job);
    AVCodecParameters *par = h->par;
    AVRational time_base = h->stream ? h->stream->time_base : (AVRational){0, 1};
    return vive_ogg_mux_header_ident(kind, par->extradata, par->extradata_size,
                                     h->out->header[0], h->out->header_len[0], par->width, par->height,
                                     par->sample_aspect_ratio.num, par->sample_aspect_ratio.den,
                                     time_base.num, time_base.den);
}

bool ff_vive_oh_metadata(uint64_t job, uint64_t offset, uint64_t *ok)
{
    ViveOggHeader *h = oh_header(job);
    uint8_t *p = ogg_write_vorbiscomment(offset, h->bitexact, &h->out->header_len[1],
                                         h->metadata, 0, h->chapters, h->nb_chapters);
    if (p)
        h->out->header[1] = p;
    *ok = p != NULL;
    return true;
}

bool ff_vive_oh_prefix(uint64_t job, uint64_t kind)
{
    OGGStreamContext *out = oh_header(job)->out;
    return vive_ogg_mux_header_prefix(kind, out->header[1], out->header_len[1]);
}

bool ff_vive_oh_mark_vp8(uint64_t job)
{
    oh_header(job)->out->isvp8 = 1;
    return true;
}

static int oh_build(ViveOggHeader job, unsigned kind)
{
    uint64_t status;
    return vive_ogg_mux_header_build((uintptr_t)&job, kind, FFMAX(job.par->extradata_size, 0),
                                     AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_EXTERNAL;
}

