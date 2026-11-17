/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tak_decode_exports.h"

typedef struct TAKDecContext {
    TAKStreamInfo ti;
    uint8_t *scratch;
    unsigned scratch_bytes;
    uint8_t state[80];
} TAKDecContext;

typedef struct TakSpan { uint8_t *data; size_t size; } TakSpan;
typedef struct TakJob {
    AVCodecContext *av;
    TAKDecContext *s;
    AVFrame *frame;
    AVPacket *packet;
    int *got;
    const uint8_t *data;
    size_t bytes;
    uint8_t *scratch_planes[TAK_MAX_CHANNELS];
} TakJob;

static TakJob *tak_job(uint64_t h) { return (void *)(uintptr_t)h; }
static TakSpan tak_frame_plane(TakJob *job, unsigned ch)
{
    AVFrame *frame = job->frame;
    uint8_t *p = frame->extended_data[ch];
    AVBufferRef *owner = av_frame_get_plane_buffer(frame, ch);
    if (!p || !owner) return (TakSpan){0};
    size_t offset = (uintptr_t)p - (uintptr_t)owner->data;
    if (offset > owner->size) return (TakSpan){0};
    return (TakSpan){p, FFMIN(owner->size - offset, (size_t)frame->linesize[0])};
}
static TakSpan tak_words(TakJob *job, unsigned ch, size_t samples)
{
    size_t bytes = samples * sizeof(int32_t);
    if (job->av->bits_per_raw_sample <= 16)
        return (TakSpan){job->scratch_planes[ch], bytes};
    TakSpan plane = tak_frame_plane(job, ch);
    plane.size = FFMIN(plane.size, bytes);
    return plane;
}

bool ff_vive_tak_header(uint64_t h, uint64_t *code, uint64_t *cursor, uint64_t *codec,
                        uint64_t *kind, uint64_t *channels, uint64_t *depth, uint64_t *rate,
                        uint64_t *layout, uint64_t *duration, uint64_t *tail)
{
    TakJob *j = tak_job(h);
    TAKStreamInfo *info = &j->s->ti;
    GetBitContext bits;
    int rc = init_get_bits8(&bits, j->packet->data, j->packet->size);
    if (rc >= 0) rc = ff_tak_decode_frame_header(j->av, &bits, info, 0);
    *code = rc;
    *cursor = 0;
    if (rc >= 0) {
#if CACHED_BITSTREAM_READER
        uint32_t fetched = (bits.ptr - bits.buffer) * 8;
#else
        uint32_t fetched = UINT32_MAX;
#endif
        *cursor = (uint64_t)fetched << 32 | (unsigned)get_bits_count(&bits);
    }
    *codec = info->codec; *kind = info->data_type; *channels = info->channels;
    *depth = info->bps; *rate = info->sample_rate; *layout = info->ch_layout;
    *duration = info->frame_samples; *tail = info->last_frame_samples;
    return true;
}

bool ff_vive_tak_crc(uint64_t h, uint64_t offset, uint64_t size, uint64_t *wrong)
{
    TakJob *j = tak_job(h);
    *wrong = offset > j->bytes || size > j->bytes - offset ||
             ff_tak_check_crc(j->data + offset, size) != 0;
    return true;
}
bool ff_vive_tak_message(uint64_t h, uint64_t reason, uint64_t n, uint64_t extra)
{
    AVCodecContext *av = tak_job(h)->av;
    switch (reason) {
    case 0: av_log(av, AV_LOG_ERROR, "invalid/unsupported bits per sample: %d\n", (int)n); break;
    case 1: av_log(av, AV_LOG_ERROR, "CRC error\n"); break;
    case 2: avpriv_report_missing_feature(av, "TAK codec type %d", (int)n); break;
    case 3: av_log(av, AV_LOG_ERROR, "unsupported data type: %d\n", (int)n); break;
    case 4: av_log(av, AV_LOG_ERROR, "invalid number of channels: %d\n", (int)n); break;
    case 5: av_log(av, AV_LOG_ERROR, "unsupported number of channels: %d\n", (int)n); break;
    case 6: av_log(av, AV_LOG_ERROR, "invalid channel 2 (%d) for %d channel(s)\n", (int)n, (int)extra); break;
    case 7: av_log(av, AV_LOG_ERROR, "unsupported/invalid number of samples\n"); break;
    case 8: av_log(av, AV_LOG_DEBUG, "overread\n"); break;
    case 9: av_log(av, AV_LOG_DEBUG, "underread\n"); break;
    }
    return true;
}
bool ff_vive_tak_depth(uint64_t h, uint64_t depth, uint64_t format)
{
    static const enum AVSampleFormat formats[] = {AV_SAMPLE_FMT_U8P, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P};
    AVCodecContext *av = tak_job(h)->av;
    av->bits_per_raw_sample = depth;
    if (format < FF_ARRAY_ELEMS(formats)) av->sample_fmt = formats[format];
    return true;
}
bool ff_vive_tak_layout(uint64_t h, uint64_t mask, uint64_t rate, uint64_t channels, uint64_t *planes)
{
    AVCodecContext *av = tak_job(h)->av;
    av->sample_rate = rate;
    av_channel_layout_uninit(&av->ch_layout);
    if (mask) av_channel_layout_from_mask(&av->ch_layout, mask);
    else av->ch_layout = (AVChannelLayout){.order=AV_CHANNEL_ORDER_UNSPEC, .nb_channels=channels};
    *planes = av->ch_layout.nb_channels;
    return true;
}
bool ff_vive_tak_frame(uint64_t h, uint64_t count, uint64_t *code)
{
    TakJob *j = tak_job(h);
    j->frame->nb_samples = count;
    int rc = ff_thread_get_buffer(j->av, j->frame, 0);
    if (rc >= 0) ff_thread_finish_setup(j->av);
    *code = rc;
    return true;
}
bool ff_vive_tak_scratch(uint64_t h, uint64_t count, uint64_t channels, uint64_t *code)
{
    TakJob *j = tak_job(h);
    int size = av_samples_get_buffer_size(NULL, channels, count, AV_SAMPLE_FMT_S32P, 0);
    if (size < 0) { *code = size; return true; }
    av_fast_malloc(&j->s->scratch, &j->s->scratch_bytes, size);
    int rc = j->s->scratch ? av_samples_fill_arrays(j->scratch_planes, NULL, j->s->scratch, channels, count, AV_SAMPLE_FMT_S32P, 0) : AVERROR(ENOMEM);
    *code = rc < 0 ? rc : 0;
    return true;
}
bool ff_vive_tak_close(uint64_t h)
{
    av_freep(&tak_job(h)->s->scratch);
    return true;
}
bool ff_vive_tak_raw(uint64_t h, uint64_t channel, uint64_t cursor, uint64_t limit, uint64_t count, uint64_t depth, uint64_t *next)
{
    TakJob *j = tak_job(h);
    TakSpan p = tak_words(j, channel, count);
    return vive_tak_raw(j->data, j->bytes, p.data, p.size, cursor, limit, count, depth, next);
}
bool ff_vive_tak_channel(uint64_t h, uint64_t channel, uint64_t cursor, uint64_t limit, uint64_t count,
                         uint64_t depth, uint64_t unit, uint64_t scale, uint64_t *next, uint64_t *lpc, uint64_t *shift)
{
    TakJob *j = tak_job(h);
    TakSpan p = tak_words(j, channel, count);
    uint8_t work[2768];
    return vive_tak_channel(j->data, j->bytes, p.data, p.size, work, sizeof(work), cursor, limit, count, depth, unit, scale, next, lpc, shift);
}
bool ff_vive_tak_pair(uint64_t h, uint64_t left, uint64_t right, uint64_t cursor, uint64_t limit,
                      uint64_t count, uint64_t mode, uint64_t *next)
{
    TakJob *j = tak_job(h);
    TakSpan a = tak_words(j, left, count), b = tak_words(j, right, count);
    uint8_t filter[32];
    return vive_tak_pair(j->data, j->bytes, a.data, a.size, b.data, b.size, filter, sizeof(filter), cursor, limit, count, mode, next);
}
bool ff_vive_tak_finish(uint64_t h, uint64_t channel, uint64_t count, uint64_t mode, uint64_t shift)
{
    TakSpan p = tak_words(tak_job(h), channel, count);
    return vive_tak_finish_plane(p.data, p.size, count, mode, shift);
}
bool ff_vive_tak_output(uint64_t h, uint64_t channel, uint64_t count, uint64_t depth)
{
    TakJob *j = tak_job(h);
    TakSpan d = tak_frame_plane(j, channel);
    if (depth == 24) return vive_tak_wide(d.data, d.size, count, HAVE_BIGENDIAN);
    TakSpan s = tak_words(j, channel, count);
    return vive_tak_narrow(s.data, s.size, d.data, d.size, count, depth, HAVE_BIGENDIAN);
}
bool ff_vive_tak_publish(uint64_t h) { *tak_job(h)->got = 1; return true; }

static av_cold int tak_decode_init(AVCodecContext *av)
{
    TakJob job = {.av=av, .s=av->priv_data};
    uint64_t status;
    return vive_tak_decoder_open((uintptr_t)&job, av->bits_per_coded_sample, AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}
static av_cold int tak_decode_close(AVCodecContext *av)
{
    TakJob job = {.av=av, .s=av->priv_data};
    return vive_tak_decoder_close((uintptr_t)&job) ? 0 : AVERROR_INVALIDDATA;
}
static int tak_decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *pkt)
{
    TakJob job = {.av=av, .s=av->priv_data, .frame=frame, .packet=pkt, .got=got, .data=pkt->data};
    uint64_t status;
    if (pkt->size < 0 || !pkt->data) return AVERROR_INVALIDDATA;
    job.bytes = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (pkt->buf) {
        size_t offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (offset > pkt->buf->size || pkt->size > pkt->buf->size - offset) return AVERROR_INVALIDDATA;
        job.bytes = FFMIN(job.bytes, pkt->buf->size - offset);
    }
    return vive_tak_decoder_receive((uintptr_t)&job, job.data, job.bytes, job.s->state, sizeof(job.s->state), pkt->size,
                                    !!(av->err_recognition & (AV_EF_CRCCHECK | AV_EF_COMPLIANT)), !!(av->err_recognition & AV_EF_EXPLODE),
                                    AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status) ? (int)status : AVERROR_INVALIDDATA;
}
#if HAVE_THREADS
static int update_thread_context(AVCodecContext *dst, const AVCodecContext *src)
{
    if (dst == src) return 0;
    TAKDecContext *to = dst->priv_data, *from = src->priv_data;
    return vive_tak_update_info((const uint8_t *)&from->ti, sizeof(from->ti), (uint8_t *)&to->ti, sizeof(to->ti)) ? 0 : AVERROR_INVALIDDATA;
}
#endif
