/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_file_exports.h"

typedef struct WvFileJob {
    AVFormatContext *format;
    AVPacket *output;
    AVPacket packet;
} WvFileJob;

static WvFileJob *wv_job(uint64_t h) { return (WvFileJob *)(uintptr_t)h; }
static WVContext *wv_private(uint64_t h) { return wv_job(h)->format->priv_data; }
static AVIOContext *wv_io(uint64_t h) { return wv_job(h)->format->pb; }

static size_t wv_packet_bytes(const AVPacket *p)
{
    if (!p->buf || !p->data || p->size < 0) return 0;
    uintptr_t offset = (uintptr_t)p->data - (uintptr_t)p->buf->data;
    return offset <= p->buf->size ? FFMIN((size_t)p->size, p->buf->size - offset) : 0;
}

bool ff_vive_wvf_position(uint64_t h, uint64_t *pos, uint64_t *tag)
{
    *pos = avio_tell(wv_io(h));
    *tag = wv_private(h)->apetag_start;
    return true;
}

bool ff_vive_wvf_fetch(uint64_t h, uint64_t pos, uint64_t *count, uint64_t *valid, uint64_t *version,
                       uint64_t *seekable, uint64_t *samples_out, uint64_t *flags_out, uint64_t *channels)
{
    WVContext *wc = wv_private(h);
    int n = avio_read(wv_io(h), wc->block_header, sizeof(wc->block_header));
    const struct vive_wv_file_block_result block =
        vive_wv_file_block(wc->block_header, FFMAX(n, 0));
    *count = n;
    *valid = block.ok;
    *version = block.out_version;
    *seekable = !!(wv_io(h)->seekable & AVIO_SEEKABLE_NORMAL);
    *samples_out = block.out_samples;
    *flags_out = block.out_flags;
    *channels = wc->chan;
    wc->pos = pos;
    wc->header = (WvHeader){.blocksize=block.out_payload, .version=block.out_version,
                             .total_samples=block.out_total, .block_idx=block.out_pts,
                             .samples=block.out_samples, .flags=block.out_flags};
    return true;
}

bool ff_vive_wvf_fields(uint64_t h, uint64_t *pos, uint64_t *size, uint64_t *samples,
                         uint64_t *flags, uint64_t *pts, uint64_t *total, uint64_t *version)
{
    const WVContext *wc = wv_private(h);
    *pos = wc->pos;
    *size = wc->header.blocksize;
    *samples = wc->header.samples;
    *flags = wc->header.flags;
    *pts = wc->header.block_idx;
    *total = wc->header.total_samples;
    *version = wc->header.version;
    return true;
}

bool ff_vive_wvf_log(uint64_t h, uint64_t event, uint64_t detail)
{
    AVFormatContext *s = wv_job(h)->format;
    switch (event) {
    case 0: av_log(s, AV_LOG_ERROR, "Invalid block header.\n"); break;
    case 1: avpriv_report_missing_feature(s, "WV version 0x%03X", (unsigned)detail); break;
    case 2: av_log(s, AV_LOG_WARNING, "Too many samples in block: %"PRIu32"\n", (uint32_t)detail); break;
    case 3: av_log(s, AV_LOG_ERROR, "Invalid WavPack stream parameters.\n"); break;
    case 4: av_log(s, AV_LOG_ERROR, "Cannot determine additional parameters\n"); break;
    }
    return true;
}

bool ff_vive_wvf_skip(uint64_t h, uint64_t size)
{
    avio_skip(wv_io(h), size);
    return true;
}

bool ff_vive_wvf_reserve(uint64_t h, uint64_t size, uint64_t append, uint64_t *offset, uint64_t *status)
{
    AVPacket *p = &wv_job(h)->packet;
    *offset = p->size;
    *status = append ? av_grow_packet(p, size) : av_new_packet(p, size);
    return true;
}

bool ff_vive_wvf_payload(uint64_t h, uint64_t offset, uint64_t size, uint64_t *status)
{
    AVPacket *p = &wv_job(h)->packet;
    size_t extent = wv_packet_bytes(p);
    uint8_t *out = p->data && offset <= extent ? p->data + offset : NULL;
    if (!vive_wv_file_packet_prefix(wv_private(h)->block_header, WV_HEADER_SIZE, out,
                                    offset <= extent ? extent - offset : 0, size)) {
        *status = AVERROR_INVALIDDATA;
        return true;
    }
    *status = avio_read(wv_io(h), out + WV_HEADER_SIZE, size);
    return true;
}

bool ff_vive_wvf_parameters(uint64_t h, uint64_t offset, uint64_t first, uint64_t *valid)
{
    WVContext *wc = wv_private(h);
    AVPacket *p = &wv_job(h)->packet;
    uint64_t rate, channels, mask, depth;
    *valid = vive_wv_file_parameters(p->data, wv_packet_bytes(p), offset, first, wc->header.flags,
                                     wc->rate, wc->chan, wc->chmask, wc->bpp, &rate, &channels, &mask, &depth);
    if (*valid) {
        wc->rate = rate;
        wc->chan = channels;
        wc->chmask = mask;
        wc->bpp = depth;
    }
    return true;
}

bool ff_vive_wvf_stream(uint64_t h, uint64_t version, uint64_t duration, uint64_t cookie,
                         uint64_t precision, uint64_t start, uint64_t numerator, uint64_t *status)
{
    WVContext *wc = wv_private(h);
    AVStream *st = avformat_new_stream(wv_job(h)->format, NULL);
    if (!st) { *status = AVERROR(ENOMEM); return true; }
    int ret = ff_alloc_extradata(st->codecpar, cookie);
    if (ret < 0) { *status = ret; return true; }
    if (!vive_wv_file_cookie(st->codecpar->extradata, st->codecpar->extradata_size, version)) {
        *status = AVERROR_INVALIDDATA;
        return true;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_WAVPACK;
    st->codecpar->sample_rate = wc->rate;
    st->codecpar->bits_per_coded_sample = wc->bpp;
    avpriv_set_pts_info(st, precision, numerator, wc->rate);
    st->start_time = start;
    st->duration = duration;
    *status = 0;
    return true;
}

bool ff_vive_wvf_layout(uint64_t h, uint64_t *count, uint64_t *mask)
{
    *count = wv_private(h)->chan;
    *mask = wv_private(h)->chmask;
    return true;
}
bool ff_vive_wvf_speakers(uint64_t h, uint64_t mask)
{
    av_channel_layout_from_mask(&wv_job(h)->format->streams[0]->codecpar->ch_layout, mask);
    return true;
}
bool ff_vive_wvf_channels(uint64_t h, uint64_t count)
{
    wv_job(h)->format->streams[0]->codecpar->ch_layout = (AVChannelLayout){.order=AV_CHANNEL_ORDER_UNSPEC,.nb_channels=count};
    return true;
}

bool ff_vive_wvf_saved(uint64_t h, uint64_t *present, uint64_t *end, uint64_t *seekable)
{
    WVContext *wc = wv_private(h);
    *present = wc->pending_kind;
    *end = wc->pending_end;
    *seekable = !!(wv_io(h)->seekable & AVIO_SEEKABLE_NORMAL);
    return true;
}

bool ff_vive_wvf_tags(uint64_t h, uint64_t *count)
{
    AVFormatContext *s = wv_job(h)->format;
    wv_private(h)->apetag_start = ff_ape_parse_tag(s);
    *count = av_dict_count(s->metadata);
    return true;
}
bool ff_vive_wvf_id3(uint64_t h) { ff_id3v1_read(wv_job(h)->format); return true; }
bool ff_vive_wvf_restore(uint64_t h, uint64_t pos) { avio_seek(wv_io(h), pos, SEEK_SET); return true; }

bool ff_vive_wvf_park(uint64_t h, uint64_t end, uint64_t firstdata, uint64_t kind)
{
    WvFileJob *job = wv_job(h);
    WVContext *wc = wv_private(h);
    av_packet_move_ref(&wc->pending, &job->packet);
    wc->pending_kind = kind;
    wc->pending_end = end;
    ffformatcontext(job->format)->data_offset = firstdata;
    return true;
}
bool ff_vive_wvf_recover(uint64_t h)
{
    WVContext *wc = wv_private(h);
    av_packet_move_ref(&wv_job(h)->packet, &wc->pending);
    wc->pending_kind = 0;
    return true;
}
bool ff_vive_wvf_discard_saved(uint64_t h)
{
    WVContext *wc = wv_private(h);
    av_packet_unref(&wc->pending);
    wc->pending_kind = 0;
    return true;
}
bool ff_vive_wvf_release(uint64_t h) { av_packet_unref(&wv_job(h)->packet); return true; }
bool ff_vive_wvf_return(uint64_t h) { av_packet_move_ref(wv_job(h)->output, &wv_job(h)->packet); return true; }
bool ff_vive_wvf_publish(uint64_t h, uint64_t pos, uint64_t pts, uint64_t duration, uint64_t stream)
{
    AVPacket *p = &wv_job(h)->packet;
    p->pos = pos;
    p->pts = pts;
    p->duration = duration;
    p->stream_index = stream;
    av_packet_move_ref(wv_job(h)->output, p);
    return true;
}

static int wv_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_wv_file_probe(p->buf, p->buf_size, &score) ? score : 0;
}
static int wv_read_header(AVFormatContext *s)
{
    WvFileJob job = {.format=s};
    uint64_t rc;
    return vive_wv_file_open((uintptr_t)&job, AVERROR_EOF, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                             AVERROR_EXTERNAL, AV_NOPTS_VALUE, &rc) ? (int)rc : AVERROR_EXTERNAL;
}
static int wv_read_packet(AVFormatContext *s, AVPacket *p)
{
    WvFileJob job = {.format=s, .output=p};
    uint64_t rc;
    return vive_wv_file_read((uintptr_t)&job, AVERROR_EOF, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                             AVERROR_EXTERNAL, &rc) ? (int)rc : AVERROR_EXTERNAL;
}
static int wv_read_close(AVFormatContext *s)
{
    WvFileJob job = {.format=s};
    return vive_wv_file_close((uintptr_t)&job) ? 0 : AVERROR_EXTERNAL;
}
