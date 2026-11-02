/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fits_registry.h"
#define VIVE_FITS_DEMUX
#include VIVE_FITS_DEMUX_BODY
typedef struct FITSHDU {
    AVFormatContext *ctx;
    AVPacket *pkt;
    FITSHeader header;
} FITSHDU;
static inline bool ff_fits_open_stream(uint64_t job, uint64_t media, uint64_t codec, uint64_t precision, uint64_t num, uint64_t den)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    AVStream *st = avformat_new_stream(s->ctx, NULL);
    if (!st)
        return false;
    st->codecpar->codec_type = media;
    st->codecpar->codec_id = codec;
    avpriv_set_pts_info(st, precision, num, den);
    return true;
}
static inline bool ff_fits_demux_primary(uint64_t job, uint64_t first)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    ((FITSContext *)s->ctx->priv_data)->first_image = first;
    return true;
}
static inline bool ff_fits_is_extension(uint64_t job, uint64_t *extension)
{
    *extension = ((FITSHDU *)(uintptr_t)job)->header.image_extension;
    return true;
}
static int fits_probe(const AVProbeData *p)
{
    uint64_t score;
    bool valid = vive_fits_probe_bytes(p->buf, p->buf_size);
    return vive_fits_probe_score(valid, AVPROBE_SCORE_MAX, &score) ? score : 0;
}
static int fits_read_header(AVFormatContext *ctx)
{
    FITSHDU s = { .ctx = ctx };
    const FITSContext *f = ctx->priv_data;
    uint64_t code;
    return vive_fits_demux_open((uintptr_t)&s, f->framerate.num, f->framerate.den,
                                AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
static inline bool ff_fits_hdu_init(uint64_t job, uint64_t state)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    return avpriv_fits_header_init(&s->header, state) == 0;
}
static inline bool ff_fits_append(uint64_t job, uint64_t count, uint64_t *amount, uint64_t *reason)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    int ret = av_append_packet(s->ctx->pb, s->pkt, count);
    if (ret < 0) {
        *reason = (int64_t)ret;
        return false;
    }
    *amount = ret;
    return true;
}
static inline bool ff_fits_block_card(uint64_t job, uint64_t offset, uint64_t *ended, uint64_t *reason)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    int ret = avpriv_fits_header_parse_line(s->ctx, &s->header, s->pkt->data + s->pkt->size - 2880 + offset, NULL);
    if (ret < 0) {
        *reason = (int64_t)ret;
        return false;
    }
    *ended = ret;
    return true;
}
static inline bool ff_fits_hdu(uint64_t job, uint64_t candidate, uint64_t *image, uint64_t *size)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    const FITSHeader *h = &s->header;
    uint64_t dims[FF_ARRAY_ELEMS(h->naxisn)];
    for (int i = 0; i < h->naxis; ++i)
        dims[i] = h->naxisn[i];
    return vive_fits_hdu_extent(dims, h->naxis, (int64_t)h->bitpix, h->groups, h->pcount, h->gcount, candidate, image, size);
}
static inline bool ff_fits_skip(uint64_t job, uint64_t size, uint64_t *reason)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    int64_t position = avio_skip(s->ctx->pb, size);
    if (position < 0) {
        *reason = position;
        return false;
    }
    return true;
}
static inline bool ff_fits_packet_size(uint64_t job, uint64_t *size)
{
    *size = ((FITSHDU *)(uintptr_t)job)->pkt->size;
    return true;
}
static inline bool ff_fits_packet_window(uint64_t job, uint64_t offset, uint64_t size, uint64_t index, uint64_t flags, uint64_t duration)
{
    AVPacket *p = ((FITSHDU *)(uintptr_t)job)->pkt;
    p->data += offset;
    p->size = size;
    p->stream_index = index;
    p->flags |= flags;
    p->duration = duration;
    return true;
}
static inline bool ff_fits_packet_clear(uint64_t job)
{
    av_packet_unref(((FITSHDU *)(uintptr_t)job)->pkt);
    return true;
}
static int fits_read_packet(AVFormatContext *ctx, AVPacket *packet)
{
    FITSHDU s = { .ctx = ctx, .pkt = packet };
    FITSContext *f = ctx->priv_data;
    uint64_t code;
    return vive_fits_read_packet((uintptr_t)&s, f->first_image, INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE,
                                 AVERROR_INVALIDDATA, AVERROR(ERANGE), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
