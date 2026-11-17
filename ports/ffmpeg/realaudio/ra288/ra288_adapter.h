/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_celp/arithmetic.h"
#ifdef VIVE_RA288_LOCAL
#include VIVE_RA288_LOCAL
#else
#include "ra288_exports.h"
#endif

typedef struct RA288Context {
    uint8_t *state;
    size_t state_size;
} RA288Context;

typedef struct RA288Job {
    AVCodecContext *ctx;
    AVFrame *frame;
} RA288Job;

static RA288Job *ra288_job(uint64_t raw) { return (RA288Job *)(uintptr_t)raw; }

bool ff_vive_ra288_format(uint64_t raw)
{
    AVCodecContext *ctx = ra288_job(raw)->ctx;
    av_channel_layout_uninit(&ctx->ch_layout);
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    ctx->sample_fmt = AV_SAMPLE_FMT_FLT;
    return true;
}

bool ff_vive_ra288_allocate(uint64_t raw, uint64_t size, uint64_t *allocated)
{
    RA288Context *s = ra288_job(raw)->ctx->priv_data;
    s->state = av_mallocz(size);
    s->state_size = size;
    *allocated = s->state != NULL;
    return true;
}

bool ff_vive_ra288_note(uint64_t raw, uint64_t event, uint64_t actual, uint64_t expected)
{
    if (!event) av_log(ra288_job(raw)->ctx, AV_LOG_ERROR, "unsupported block align\n");
    else av_log(ra288_job(raw)->ctx, AV_LOG_ERROR, "Error! Input buffer is too small [%d<%d]\n",
                (int)actual, (int)expected);
    return true;
}

bool ff_vive_ra288_buffer(uint64_t raw, uint64_t count, uint64_t *status)
{
    RA288Job *j = ra288_job(raw);
    j->frame->nb_samples = count;
    *status = ff_get_buffer(j->ctx, j->frame, 0);
    return true;
}

bool ff_vive_ra288_render(uint64_t raw, const uint8_t *src, size_t length)
{
    RA288Job *j = ra288_job(raw);
    RA288Context *s = j->ctx->priv_data;
    return vive_ra288_packet(src, length, s->state, s->state_size, j->frame->data[0],
                             j->frame->nb_samples * sizeof(float), HAVE_BIGENDIAN,
                             VIVE_CELP_BLOCK_SCHEDULE, VIVE_CELP_TAIL_GROUP,
                             VIVE_CELP_NEGATIVE_TAIL_PRODUCT);
}

static av_cold int ra288_decode_init(AVCodecContext *ctx)
{
    RA288Job job = { ctx, NULL };
    uint64_t status;
    return vive_ra288_open((uintptr_t)&job, ctx->block_align, AVERROR_PATCHWELCOME, AVERROR(ENOMEM),
                           &status) ? (int)status : AVERROR_EXTERNAL;
}

static int ra288_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    RA288Job job = { ctx, frame };
    uint64_t status, published;
    if (!vive_ra288_receive((uintptr_t)&job, packet->data, packet->size, ctx->block_align,
                            AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &status, &published))
        return AVERROR_EXTERNAL;
    *got = (int)published;
    return (int)status;
}

static av_cold int ra288_close(AVCodecContext *ctx)
{
    RA288Context *s = ctx->priv_data;
    av_freep(&s->state);
    return 0;
}
