/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_celp/arithmetic.h"
#ifdef VIVE_G728_LOCAL
#include VIVE_G728_LOCAL
#else
#include "g728_exports.h"
#endif

typedef struct G728Context {
    uint8_t *state;
    size_t size;
} G728Context;

typedef struct G728Job {
    AVCodecContext *ctx;
    AVFrame *frame;
} G728Job;

static uint8_t g728_table_data[1300];
static bool g728_tables_ready;

static av_cold void g728_init_tables(void)
{
    g728_tables_ready = vive_g728_tables(g728_table_data, sizeof(g728_table_data), HAVE_BIGENDIAN);
}

bool ff_vive_g728_allocate(uint64_t raw, uint64_t size, uint64_t *ready)
{
    G728Job *job = (G728Job *)(uintptr_t)raw;
    G728Context *s = job->ctx->priv_data;
    s->state = av_mallocz(size);
    s->size = size;
    *ready = s->state != NULL;
    return !*ready || vive_g728_init(s->state, s->size, HAVE_BIGENDIAN);
}

bool ff_vive_g728_setup(uint64_t raw, uint64_t rate)
{
    static AVOnce once = AV_ONCE_INIT;
    G728Job *job = (G728Job *)(uintptr_t)raw;
    AVCodecContext *ctx = job->ctx;
    ctx->sample_rate = rate;
    ctx->sample_fmt = AV_SAMPLE_FMT_FLT;
    av_channel_layout_uninit(&ctx->ch_layout);
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    ff_thread_once(&once, g728_init_tables);
    return g728_tables_ready;
}

bool ff_vive_g728_buffer(uint64_t raw, uint64_t count, uint64_t *status)
{
    G728Job *job = (G728Job *)(uintptr_t)raw;
    job->frame->nb_samples = count;
    *status = ff_get_buffer(job->ctx, job->frame, 0);
    return true;
}

bool ff_vive_g728_render(uint64_t raw, const uint8_t *src, size_t length)
{
    G728Job *job = (G728Job *)(uintptr_t)raw;
    G728Context *s = job->ctx->priv_data;
    return vive_g728_packet(src, length, g728_table_data, sizeof(g728_table_data), s->state,
                            s->size, job->frame->data[0], job->frame->nb_samples * sizeof(float),
                            HAVE_BIGENDIAN, VIVE_CELP_BLOCK_SCHEDULE, VIVE_CELP_TAIL_GROUP,
                            VIVE_CELP_NEGATIVE_TAIL_PRODUCT);
}

static av_cold int g728_decode_init(AVCodecContext *ctx)
{
    G728Job job = { ctx, NULL };
    uint64_t status;
    return vive_g728_open((uintptr_t)&job, ctx->sample_rate, AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_EXTERNAL;
}

static av_cold int g728_decode_close(AVCodecContext *ctx)
{
    G728Context *s = ctx->priv_data;
    av_freep(&s->state);
    return 0;
}

static int g728_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    G728Job job = { ctx, frame };
    uint64_t status, published;
    if (!vive_g728_receive((uintptr_t)&job, pkt->data, pkt->size,
                           (INT_MAX - FFMAX(7, AV_INPUT_BUFFER_PADDING_SIZE * 8) - 1) / 8,
                           AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &status, &published))
        return AVERROR_EXTERNAL;
    *got = (int)published;
    return (int)status;
}
