/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_OSQ_DECODER_LOCAL
#include VIVE_OSQ_DECODER_LOCAL
#else
#include "osq_exports.h"
#endif
#include "osq_bit_state.h"

typedef struct OSQContext {
    uint8_t state[32], channels[96];
    uint8_t *bitstream, *plane[2];
    size_t extent;
    AVPacket *packet;
} OSQContext;

typedef struct OSQDecode {
    AVCodecContext *ctx;
    AVFrame *frame;
} OSQDecode;

static OSQDecode *osq_job(uint64_t h) { return (OSQDecode *)(uintptr_t)h; }
static OSQContext *osq_state(uint64_t h) { return osq_job(h)->ctx->priv_data; }

bool ff_vive_osq_note(uint64_t h, uint64_t event)
{
    AVCodecContext *ctx = osq_job(h)->ctx;
    switch (event) {
    case 1: av_log(ctx, AV_LOG_ERROR, "Unsupported version.\n"); break;
    case 2: avpriv_request_sample(ctx, "coding mode 2"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "overread!\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "invalid channel parameters\n"); break;
    }
    return true;
}

bool ff_vive_osq_set_rate(uint64_t h, uint64_t rate)
{
    osq_job(h)->ctx->sample_rate = (int32_t)rate;
    return true;
}

bool ff_vive_osq_set_channels(uint64_t h, uint64_t channels)
{
    AVChannelLayout *layout = &osq_job(h)->ctx->ch_layout;
    av_channel_layout_uninit(layout);
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

bool ff_vive_osq_set_format(uint64_t h, uint64_t unit, uint64_t depth)
{
    AVCodecContext *ctx = osq_job(h)->ctx;
    ctx->sample_fmt = unit == 1 ? AV_SAMPLE_FMT_U8P : (unit == 2 ? AV_SAMPLE_FMT_S16P : AV_SAMPLE_FMT_S32P);
    ctx->bits_per_raw_sample = depth;
    return true;
}

bool ff_vive_osq_allocate(uint64_t h, uint64_t part, uint64_t count, uint64_t *ok)
{
    OSQContext *s = osq_state(h);
    if (part) {
        s->plane[part - 1] = av_calloc(count, sizeof(int32_t));
        *ok = !!s->plane[part - 1];
    } else {
        s->extent = count + AV_INPUT_BUFFER_PADDING_SIZE;
        s->bitstream = av_calloc(s->extent, 1);
        *ok = !!s->bitstream;
    }
    return true;
}

bool ff_vive_osq_release(uint64_t h, uint64_t part)
{
    OSQContext *s = osq_state(h);
    if (part)
        av_freep(&s->plane[part - 1]);
    else
        av_freep(&s->bitstream);
    return true;
}

bool ff_vive_osq_packet(uint64_t h, uint64_t *present, uint64_t *size)
{
    AVPacket *packet = osq_state(h)->packet;
    *present = !!packet->data;
    *size = packet->size;
    return true;
}

bool ff_vive_osq_fetch(uint64_t h, uint64_t *status)
{
    *status = ff_decode_get_packet(osq_job(h)->ctx, osq_state(h)->packet);
    return true;
}

bool ff_vive_osq_unref(uint64_t h)
{
    av_packet_unref(osq_state(h)->packet);
    return true;
}

bool ff_vive_osq_append(uint64_t h, uint64_t offset, uint8_t *dst, size_t n)
{
    const uint8_t *src = osq_state(h)->packet->data;
    return vive_osq_copy(src ? src + offset : NULL, n, dst, n);
}

bool ff_vive_osq_frame(uint64_t h, uint64_t n, uint64_t *status, uint64_t *format)
{
    OSQDecode *job = osq_job(h);
    job->frame->nb_samples = n;
    *status = n ? ff_get_buffer(job->ctx, job->frame, 0) : 0;
    switch (job->ctx->sample_fmt) {
    case AV_SAMPLE_FMT_U8P:  *format = 8; break;
    case AV_SAMPLE_FMT_S16P: *format = 16; break;
    case AV_SAMPLE_FMT_S32P: *format = 32; break;
    default: *format = 0;
    }
    return true;
}

bool ff_vive_osq_reconstruct(uint64_t h, const uint8_t *src, size_t extent,
                             uint8_t *state, size_t state_size, uint64_t used, uint64_t frames,
                             uint64_t count, uint64_t channels, uint64_t *bytes, uint64_t *status)
{
    OSQContext *s = osq_state(h);
    GetBitContext gb;
    uint8_t bits[24] = {0};
    uint64_t reason;
    size_t plane = (frames + 5) * 4;
    int rc = init_get_bits8(&gb, src, used);
    *bytes = 0;
    if (rc < 0) {
        *status = rc;
        return true;
    }
    vive_ff_load_bits(bits, &gb);
    bits[20] |= !HAVE_FAST_64BIT << 2;
    *status = !vive_osq_decode_block(h, src, extent, bits, sizeof(bits), s->channels, sizeof(s->channels),
                                     s->plane[0], plane, s->plane[1], channels == 2 ? plane : 0,
                                     state, state_size, count, channels, bytes, &reason) || reason
            ? AVERROR_INVALIDDATA : 0;
    return true;
}

bool ff_vive_osq_deliver(uint64_t h, uint64_t ch, uint64_t count, uint64_t frames,
                         uint64_t format, uint64_t depth)
{
    OSQDecode *job = osq_job(h);
    return vive_osq_output_plane(osq_state(h)->plane[ch], (frames + 5) * 4,
                                 job->frame->extended_data[ch], job->frame->linesize[0],
                                 count, format, depth, HAVE_BIGENDIAN);
}

static av_cold int osq_init(AVCodecContext *ctx)
{
    OSQContext *s = ctx->priv_data;
    OSQDecode job = { ctx, NULL };
    uint64_t rc;
    if (!vive_osq_decoder_open((uintptr_t)&job, ctx->extradata, ctx->extradata_size,
                               s->state, sizeof(s->state), AVERROR(EINVAL), AVERROR_INVALIDDATA,
                               AVERROR(ENOMEM), &rc))
        return AVERROR_INVALIDDATA;
    if (!rc)
        s->packet = ctx->internal->in_pkt;
    return (int)rc;
}

static int osq_receive_frame(AVCodecContext *ctx, AVFrame *frame)
{
    OSQContext *s = ctx->priv_data;
    OSQDecode job = { ctx, frame };
    uint64_t rc;
    return vive_osq_decoder_receive((uintptr_t)&job, s->state, sizeof(s->state), s->bitstream, s->extent,
                                    AVERROR_INVALIDDATA, AVERROR(EAGAIN), AVERROR_EOF, AVERROR_BUG, &rc)
               ? (int)rc : AVERROR_INVALIDDATA;
}

static av_cold void osq_flush(AVCodecContext *ctx)
{
    OSQContext *s = ctx->priv_data;
    vive_osq_decoder_flush(s->state, sizeof(s->state));
}

static av_cold int osq_close(AVCodecContext *ctx)
{
    OSQDecode job = { ctx, NULL };
    OSQContext *s = ctx->priv_data;
    return vive_osq_decoder_close((uintptr_t)&job, s->state, sizeof(s->state)) ? 0 : AVERROR_INVALIDDATA;
}
