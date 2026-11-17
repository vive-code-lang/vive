/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg FLAC decoder, copyright 2003 Alex Beregszaszi.
 * Bind the checked packet controller to FFmpeg's layout, buffer and frame APIs.
 */
#ifndef VIVE_FFMPEG_FLAC_FRAME_H
#define VIVE_FFMPEG_FLAC_FRAME_H
#include "flac_vive.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

typedef struct FLACContext {
    AVClass *class;
    uint8_t state[12];
    int buggy_lpc;
    uint8_t *pcm;
    unsigned pcm_capacity;
} FLACContext;

typedef struct FlacDecodeJob {
    AVCodecContext *ctx;
    AVFrame *frame;
    const AVPacket *packet;
} FlacDecodeJob;

static FlacDecodeJob *flac_job(uint64_t job) { return (FlacDecodeJob *)(uintptr_t)job; }

bool ff_vive_flac_current_layout(uint64_t job, uint64_t *count, uint64_t *specified)
{
    const AVChannelLayout *layout = &flac_job(job)->ctx->ch_layout;
    *count = layout->nb_channels;
    *specified = layout->order != AV_CHANNEL_ORDER_UNSPEC;
    return true;
}

bool ff_vive_flac_install_layout(uint64_t job, uint64_t mask)
{
    AVChannelLayout *layout = &flac_job(job)->ctx->ch_layout;
    av_channel_layout_uninit(layout);
    return av_channel_layout_from_mask(layout, mask) >= 0;
}

bool ff_vive_flac_set_rate(uint64_t job, uint64_t rate)
{
    flac_job(job)->ctx->sample_rate = rate;
    return true;
}

bool ff_vive_flac_set_depth(uint64_t job, uint64_t bps)
{
    flac_job(job)->ctx->bits_per_raw_sample = bps;
    return true;
}

bool ff_vive_flac_set_format(uint64_t job, uint64_t width)
{
    AVCodecContext *ctx = flac_job(job)->ctx;
    enum AVSampleFormat fmt = width == 2 ? AV_SAMPLE_FMT_S16 : AV_SAMPLE_FMT_S32;
    ctx->sample_fmt = av_sample_fmt_is_planar(ctx->request_sample_fmt) ? av_get_planar_sample_fmt(fmt) : fmt;
    return true;
}

bool ff_vive_flac_reserve(uint64_t job, uint64_t channels, uint64_t max_block, uint64_t *status)
{
    FLACContext *s = flac_job(job)->ctx->priv_data;
    int size = av_samples_get_buffer_size(NULL, channels, max_block, AV_SAMPLE_FMT_S32P, 0);
    if (size >= 0) {
        av_fast_malloc(&s->pcm, &s->pcm_capacity, size);
        size = s->pcm ? 0 : AVERROR(ENOMEM);
    }
    *status = size;
    return true;
}

bool ff_vive_flac_reconstruct(uint64_t job, const uint8_t *src, size_t size, uint64_t expected,
                              uint64_t channels, uint64_t bps, uint64_t block, uint64_t assignment,
                              uint64_t first, uint64_t crc_mode, uint64_t buggy,
                              uint64_t *pcm_used, uint64_t *consumed, uint64_t *crc_action, uint64_t *overread,
                              uint64_t *issue, uint64_t *first_arg, uint64_t *second_arg)
{
    AVCodecContext *ctx = flac_job(job)->ctx;
    FLACContext *s = ctx->priv_data;
    unsigned packing = 0;
#if ARCH_X86 && HAVE_X86ASM
    /* Packed S16 paths using PACKSSDW in flacdsp_init_x86: correlated stereo,
       independent four/six channels, and independent eight channels. */
    if (ctx->sample_fmt == AV_SAMPLE_FMT_S16) {
        int flags = av_get_cpu_flags();
        packing = !!EXTERNAL_SSE2(flags) | (!!EXTERNAL_SSSE3(flags) << 1) |
                  ((ARCH_X86_64 && (EXTERNAL_SSSE3(flags) || EXTERNAL_AVX(flags))) << 2);
    }
#endif
    return vive_flac_decode_body(src, size, s->pcm, expected, channels, bps, block, assignment,
                                 first, crc_mode, buggy, packing, pcm_used, consumed, crc_action,
                                 overread, issue, first_arg, second_arg);
}

bool ff_vive_flac_request_frame(uint64_t job, uint64_t block, uint64_t *status,
                                uint64_t *width, uint64_t *planar)
{
    FlacDecodeJob *j = flac_job(job);
    j->frame->nb_samples = block;
    *status = ff_thread_get_buffer(j->ctx, j->frame, 0);
    *width = av_get_bytes_per_sample(j->frame->format);
    *planar = av_sample_fmt_is_planar(j->frame->format);
    return true;
}

bool ff_vive_flac_deliver_plane(uint64_t job, uint64_t pcm_used, uint64_t channels,
                                uint64_t ch, uint64_t planar, uint64_t input_width, uint64_t width)
{
    FlacDecodeJob *j = flac_job(job);
    FLACContext *s = j->ctx->priv_data;
    AVFrame *frame = j->frame;
    return vive_flac_output_plane(s->pcm, pcm_used, frame->extended_data[ch], frame->linesize[0],
                                  channels, ch, planar, input_width, width, HAVE_BIGENDIAN);
}

bool ff_vive_flac_diagnose(uint64_t job, uint64_t event, uint64_t first, uint64_t second)
{
    FlacDecodeJob *j = flac_job(job);
    static const struct { int level; const char *message; } stream_events[] = {
        { AV_LOG_ERROR,   "invalid header\n" },
        { AV_LOG_ERROR,   "extradata NULL or too small.\n" },
        { AV_LOG_ERROR,   "extradata too small.\n" },
        { AV_LOG_WARNING, "extradata contains %"PRId64" bytes too many.\n" },
        { AV_LOG_WARNING, "invalid max blocksize: %"PRId64"\n" },
        { AV_LOG_ERROR,   "invalid bps: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "skipping flac header packet 1\n" },
        { AV_LOG_DEBUG,   "skipping vorbis comment\n" },
        { AV_LOG_DEBUG,   "underread: %"PRId64" orig size: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "  Max Blocksize: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "  Max Framesize: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "  Samplerate: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "  Channels: %"PRId64"\n" },
        { AV_LOG_DEBUG,   "  Bits: %"PRId64"\n" },
    };
    if (event >= 25) {
        av_log(j->ctx, stream_events[event - 25].level, stream_events[event - 25].message,
               (int64_t)first, (int64_t)second);
        return true;
    }
    switch (event) {
    case 1:
        av_log(j->ctx, AV_LOG_ERROR, "CRC error at PTS %"PRId64"\n", j->packet->pts);
        return true;
    case 2: av_log(j->ctx, AV_LOG_ERROR, "bps not found in STREAMINFO or frame header\n"); break;
    case 3: av_log(j->ctx, AV_LOG_ERROR, "switching bps mid-stream is not supported\n"); break;
    case 4: av_log(j->ctx, AV_LOG_ERROR, "blocksize %"PRIu64" > %"PRIu64"\n", first, second); break;
    case 5: av_log(j->ctx, AV_LOG_ERROR, "sample rate not found in STREAMINFO or frame header\n"); break;
    case 7: av_log(j->ctx, AV_LOG_ERROR, "invalid sync code\n"); break;
    case 8: av_log(j->ctx, AV_LOG_ERROR, "invalid channel mode: %"PRIu64"\n", first); break;
    case 9: av_log(j->ctx, AV_LOG_ERROR, "invalid sample size code (%"PRIu64")\n", first); break;
    case 10: av_log(j->ctx, AV_LOG_ERROR, "broken stream, invalid padding\n"); break;
    case 11: av_log(j->ctx, AV_LOG_ERROR, "sample/frame number invalid; utf8 fscked\n"); break;
    case 12: av_log(j->ctx, AV_LOG_ERROR, "reserved blocksize code: 0\n"); break;
    case 13: av_log(j->ctx, AV_LOG_ERROR, "illegal sample rate code %"PRIu64"\n", first); break;
    case 14: av_log(j->ctx, AV_LOG_ERROR, "header crc mismatch\n"); break;
    case 15: av_log(j->ctx, AV_LOG_ERROR, "invalid residual\n"); break;
    case 16: av_log(j->ctx, AV_LOG_ERROR, "illegal residual coding method %"PRIu64"\n", first); break;
    case 17: av_log(j->ctx, AV_LOG_ERROR, "invalid rice order: %"PRIu64" blocksize %"PRIu64"\n", first, second); break;
    case 18: av_log(j->ctx, AV_LOG_ERROR, "invalid predictor order: %"PRIu64" > %"PRIu64"\n", first, second); break;
    case 19: av_log(j->ctx, AV_LOG_ERROR, "invalid subframe padding\n"); break;
    case 20: av_log(j->ctx, AV_LOG_ERROR, "invalid coding type\n"); break;
    case 21: av_log(j->ctx, AV_LOG_ERROR, "invalid coeff precision\n"); break;
    case 22: av_log(j->ctx, AV_LOG_ERROR, "qlevel %"PRId64" not supported, maybe buggy stream\n", (int64_t)first); break;
    case 23: av_log(j->ctx, AV_LOG_ERROR, "Invalid number of wasted bits > available bits (%"PRIu64") - left=%"PRId64"\n", first, (int64_t)second); break;
    case 24:
        av_log(j->ctx, AV_LOG_ERROR, "overread: %"PRIu64"\n", first);
        return true;
    }
    if (event >= 7 && event <= 14)
        av_log(j->ctx, AV_LOG_ERROR, "invalid frame header\n");
    av_log(j->ctx, AV_LOG_ERROR, "decode_frame() failed\n");
    return true;
}

static av_cold int flac_decode_init(AVCodecContext *ctx)
{
    FLACContext *s = ctx->priv_data;
    FlacDecodeJob job = { .ctx = ctx };
    uint64_t status;
    if (!ctx->extradata)
        return 0;
    return vive_flac_decoder_open((uintptr_t)&job, ctx->extradata, ctx->extradata_size,
                                  s->state, sizeof(s->state), 0, av_get_bytes_per_sample(ctx->request_sample_fmt),
                                  AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_INVALIDDATA;
}

static int flac_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got_frame, AVPacket *packet)
{
    FLACContext *s = ctx->priv_data;
    FlacDecodeJob job = { ctx, frame, packet };
    uint64_t status, published;
    int flags = ctx->err_recognition;
    int crc = (flags & (AV_EF_CRCCHECK | AV_EF_COMPLIANT)) ? 1 + !!(flags & AV_EF_EXPLODE) : 0;
    *got_frame = 0;
    if (!vive_flac_decoder_receive((uintptr_t)&job, packet->data, packet->size, s->state, sizeof(s->state),
                                   av_get_bytes_per_sample(ctx->request_sample_fmt), crc, s->buggy_lpc,
                                   AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &status, &published))
        return AVERROR_INVALIDDATA;
    *got_frame = published;
    return (int)status;
}

static av_cold int flac_decode_close(AVCodecContext *ctx)
{
    FLACContext *s = ctx->priv_data;
    av_freep(&s->pcm);
    return 0;
}
#endif
