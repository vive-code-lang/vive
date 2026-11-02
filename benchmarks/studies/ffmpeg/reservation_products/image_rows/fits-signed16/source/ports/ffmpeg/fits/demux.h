/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_FITS_DEMUX
#include VIVE_FITS_DEMUX_BODY
typedef struct FITSHDU {
    AVFormatContext *ctx;
    AVPacket *pkt;
    FITSHeader header;
} FITSHDU;
static inline bool ff_fits_hdu_init(uint64_t job, uint64_t first)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    return avpriv_fits_header_init(&s->header, first ? STATE_SIMPLE : STATE_XTENSION) == 0;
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
static inline bool ff_fits_hdu(uint64_t job, uint64_t *image, uint64_t *size)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    FITSContext *ctx = s->ctx->priv_data;
    const FITSHeader *h = &s->header;
    uint64_t dims[FF_ARRAY_ELEMS(h->naxisn)];
    for (int i = 0; i < h->naxis; ++i)
        dims[i] = h->naxisn[i];
    bool candidate = ctx->first_image || h->image_extension;
    ctx->first_image = 0;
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
static inline bool ff_fits_packet_window(uint64_t job, uint64_t size, uint64_t *reason)
{
    FITSHDU *s = (FITSHDU *)(uintptr_t)job;
    AVPacket *p = s->pkt;
    p->data += 80;
    p->size -= 80;
    if (size > INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE - p->size) {
        *reason = (int64_t)AVERROR(ERANGE);
        return false;
    }
    p->stream_index = 0;
    p->flags |= AV_PKT_FLAG_KEY;
    p->duration = 1;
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
    return vive_fits_read_packet((uintptr_t)&s, f->first_image, AVERROR_INVALIDDATA, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
