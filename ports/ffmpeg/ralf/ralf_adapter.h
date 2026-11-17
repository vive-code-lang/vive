/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_RALF_LOCAL
#include VIVE_RALF_LOCAL
#else
#include "ralf_exports.h"
#endif
#include "libavutil/thread.h"

typedef struct RALFContext {
    uint8_t state[8], fragment[16384 + AV_INPUT_BUFFER_PADDING_SIZE], sizes[4096 * 2];
    uint8_t filter[64 * 4], samples[2][4096 * 4];
} RALFContext;

typedef struct RALFJob {
    AVCodecContext *ctx;
    AVFrame *frame;
} RALFJob;

/* One process-wide expansion of the pinned immutable Huffman lengths. */
static uint8_t ralf_directory[3 * 253 * 8], ralf_cells[554956 * 4];
static bool ralf_books_ready;

static av_cold void ralf_init_books(void)
{
    uint8_t ranks[17 * 2], records[644 * 4];
    uint64_t used;
    ralf_books_ready = vive_ralf_build(ralf_directory, sizeof(ralf_directory), ralf_cells, sizeof(ralf_cells),
                                       ranks, sizeof(ranks), records, sizeof(records), &used);
}

static RALFJob *ralf_job(uint64_t h) { return (RALFJob *)(uintptr_t)h; }

bool ff_vive_ralf_note(uint64_t h, uint64_t event, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = ralf_job(h)->ctx;
    switch (event) {
    case 1: av_log(ctx, AV_LOG_ERROR, "Extradata is not groovy, dude\n"); break;
    case 2: avpriv_request_sample(ctx, "Unknown version %X", (unsigned)a); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Invalid coding parameters %d Hz %d ch\n", (int32_t)a, (int32_t)b); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "invalid frame size %d\n", (int32_t)a); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Wrong packet's breath smells of wrong data!\n"); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "Wrong packet tails are wrong!\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "too short packets are too short!\n"); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Decoder's stomach is crying, it ate too many samples\n"); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "I'm pedaling backwards\n"); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "Sir, I got carsick in your office. Not decoding the rest of packet.\n"); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "short packets are short!\n"); break;
    }
    return true;
}

bool ff_vive_ralf_rate(uint64_t h, uint64_t rate)
{
    ralf_job(h)->ctx->sample_rate = (int32_t)rate;
    return true;
}

bool ff_vive_ralf_channels(uint64_t h, uint64_t channels)
{
    AVCodecContext *ctx = ralf_job(h)->ctx;
    ctx->sample_fmt = AV_SAMPLE_FMT_S16P;
    av_channel_layout_uninit(&ctx->ch_layout);
    av_channel_layout_default(&ctx->ch_layout, channels);
    return true;
}

bool ff_vive_ralf_deliver(uint64_t h, const uint8_t *src, size_t extent, const uint8_t *sizes, size_t sizes_bytes,
                          uint64_t start, uint64_t size, uint64_t blocks, uint64_t channels,
                          uint64_t maximum, uint64_t *status, uint64_t *decoded)
{
    RALFJob *job = ralf_job(h);
    RALFContext *s = job->ctx->priv_data;
    AVFrame *frame = job->frame;
    frame->nb_samples = maximum;
    *decoded = 0;
    *status = ff_get_buffer(job->ctx, frame, 0);
    if (*status)
        return true;
    if (!vive_ralf_blocks(h, src, extent, sizes, sizes_bytes, ralf_directory, sizeof(ralf_directory),
                          ralf_cells, sizeof(ralf_cells), s->filter, sizeof(s->filter),
                          s->samples[0], sizeof(s->samples[0]), s->samples[1], sizeof(s->samples[1]),
                          frame->data[0], frame->linesize[0], frame->data[1], channels == 2 ? frame->linesize[0] : 0,
                          start, size, blocks, channels, maximum, HAVE_BIGENDIAN, decoded))
        *status = AVERROR_INVALIDDATA;
    frame->nb_samples = *decoded;
    return true;
}

static av_cold int decode_init(AVCodecContext *ctx)
{
    static AVOnce once = AV_ONCE_INIT;
    RALFContext *s = ctx->priv_data;
    RALFJob job = { ctx, NULL };
    uint64_t status;
    if (!vive_ralf_open((uintptr_t)&job, ctx->extradata, ctx->extradata_size, s->state, sizeof(s->state),
                        AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &status))
        return AVERROR_INVALIDDATA;
    if (status)
        return (int)status;
    ff_thread_once(&once, ralf_init_books);
    return ralf_books_ready ? 0 : AVERROR_INVALIDDATA;
}

static int decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    RALFContext *s = ctx->priv_data;
    RALFJob job = { ctx, frame };
    uint64_t status, decoded;
    if (!vive_ralf_packet((uintptr_t)&job, packet->data, (size_t)packet->size + AV_INPUT_BUFFER_PADDING_SIZE,
                          s->fragment, sizeof(s->fragment), s->state, sizeof(s->state), s->sizes, sizeof(s->sizes),
                          packet->size, AVERROR_INVALIDDATA, &status, &decoded))
        return AVERROR_INVALIDDATA;
    *got = decoded != 0;
    return status ? (int)status : packet->size;
}

static av_cold void decode_flush(AVCodecContext *ctx)
{
    RALFContext *s = ctx->priv_data;
    vive_ralf_flush(s->state, sizeof(s->state));
}
