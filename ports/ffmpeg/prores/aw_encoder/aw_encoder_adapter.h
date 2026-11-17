/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg ProRes AW, Copyright (c) 2011 Anatoliy Wasserman and 2012 Konstantin Shishkov. */
#ifdef VIVE_PRORES_AW_LOCAL
#include VIVE_PRORES_AW_LOCAL
#else
#include "aw_encoder_vive.h"
#endif

typedef struct {
    AVClass *class;
    char *vendor;
    uint8_t *edge[3], *alpha;
    uint8_t luma[16][64 * 4], chroma[16][64 * 4], scan[64];
    int pixel, interlaced;
} ProresContext;

enum { AW_TILE_BYTES = DEFAULT_SLICE_MB_WIDTH * 16 * 16 * sizeof(int16_t) };

typedef struct {
    AVCodecContext *codec;
    const AVFrame *frame;
    uint8_t blocks[3][AW_TILE_BYTES];
    uint8_t *plane[3];
} ViveAWJob;

typedef struct {
    const uint8_t *base;
    size_t length, origin;
    int stride, width;
} ViveAWPlane;

static ViveAWPlane aw_input(ViveAWJob *job, int plane)
{
    ProresContext *ctx = job->codec->priv_data;
    const AVFrame *frame = job->frame;
    const uint8_t *first = frame->data[plane];
    const AVBufferRef *ref = av_frame_get_plane_buffer(frame, plane);
    int chroma = plane == 1 || plane == 2;
    int width = job->codec->width >> (chroma && ctx->pixel == 0);
    int stride = frame->linesize[plane];
    if (ref)
        return (ViveAWPlane){ ref->data, ref->size, first - ref->data, stride, width };
    ptrdiff_t last = (ptrdiff_t)(job->codec->height - 1) * stride;
    size_t back = last < 0 ? -last : 0;
    return (ViveAWPlane){ first - back, (size_t)(last < 0 ? -last : last) + width * 2,
                          back, stride, width };
}

bool ff_vive_aw_prepare(uint64_t handle, uint64_t plane, uint64_t x, uint64_t y,
                        uint64_t count, uint64_t role, uint64_t field, uint64_t edge)
{
    ViveAWJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->codec->priv_data;
    ViveAWPlane src = aw_input(job, plane);
    job->plane[plane] = edge ? ctx->edge[plane] : job->blocks[plane];
    return vive_prores_aw_blocks(src.base, src.length, job->plane[plane],
                                 count * (role == 1 ? 256 : 512), src.origin, src.stride,
                                 src.width, job->codec->height, x, y, count, role, field, edge,
                                 HAVE_BIGENDIAN);
}

bool ff_vive_aw_plane(uint64_t handle, uint64_t plane, uint64_t count, uint64_t qp,
                      uint8_t *dst, size_t cap, uint64_t *size)
{
    ViveAWJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->codec->priv_data;
    const uint8_t *matrix = plane ? ctx->chroma[qp - 1] : ctx->luma[qp - 1];
    return vive_prores_aw_coefficients(job->plane[plane], count * 128, matrix, 64 * 4,
                                       ctx->scan, sizeof(ctx->scan), dst, cap, count,
                                       HAVE_BIGENDIAN, size);
}

bool ff_vive_aw_alpha(uint64_t handle, uint64_t x, uint64_t y, uint64_t count,
                      uint64_t field, uint8_t *dst, size_t cap, uint64_t *size)
{
    ViveAWJob *job = (void *)(uintptr_t)handle;
    ProresContext *ctx = job->codec->priv_data;
    ViveAWPlane src = aw_input(job, 3);
    size_t length = count * 512;
    if (!vive_prores_aw_alpha_samples(src.base, src.length, ctx->alpha, length, src.origin,
                                      src.stride, src.width, job->codec->height, x, y, count,
                                      field, HAVE_BIGENDIAN))
        return false;
    if (vive_prores_aw_alpha(ctx->alpha, length, dst, cap, count, HAVE_BIGENDIAN, size))
        return true;
    av_log(job->codec, AV_LOG_ERROR, "Underestimated required buffer size.\n");
    return false;
}

bool ff_vive_aw_messages(uint64_t handle, uint64_t field, uint64_t invalid)
{
    ViveAWJob *job = (void *)(uintptr_t)handle;
    static const char *const modes[] = { "use progressive encoding\n",
        "use interlaced encoding, top field first\n", "use interlaced encoding, bottom field first\n" };
    av_log(job->codec, AV_LOG_DEBUG, "%s", modes[field]);
    const unsigned values[] = { job->frame->color_primaries, job->frame->color_trc, job->frame->colorspace };
    static const char *const names[] = { "frame color primaries", "frame color trc", "frame colorspace" };
    for (int i = 0; i < 3; i++)
        if (invalid & (1 << i))
            av_log(job->codec, AV_LOG_DEBUG, "%s %d are not supported. Set to default value : %d\n",
                   names[i], (int)values[i], 0);
    return true;
}

static av_cold int prores_encode_init(AVCodecContext *codec)
{
    static const char *const errors[] = { NULL, "frame width needs to be multiple of 2\n",
        "The maximum dimensions are 65534x65535\n", "vendor ID should be 4 bytes\n",
        "unknown profile %d, use [0 - apco, 1 - apcs, 2 - apcn (default), 3 - apch, 4 - ap4h, 5 - ap4x]\n",
        "encoding with ProRes 444/Xq (ap4h/ap4x) profile, need YUV444P10 input\n",
        "encoding with ProRes Proxy/LT/422/422 HQ (apco, apcs, apcn, ap4h) profile, need YUV422P10 input\n" };
    static const char *const names[] = { "standard (apcn)", "4444 (ap4h)", "4444+ (ap4h)" };
    ProresContext *ctx = codec->priv_data;
    uint64_t status, profile, edge, alpha, tag;
    int automatic = codec->profile == AV_PROFILE_UNKNOWN;
    codec->bits_per_raw_sample = 10;
    ctx->interlaced = !!(codec->flags & AV_CODEC_FLAG_INTERLACED_DCT);
    ctx->pixel = codec->pix_fmt == AV_PIX_FMT_YUV422P10 ? 0 : codec->pix_fmt == AV_PIX_FMT_YUVA444P10 ? 2 : 1;
    if (!vive_prores_aw_config(codec->width, codec->height, strlen(ctx->vendor), ctx->pixel,
                               codec->profile, automatic, &status, &profile, &edge, &alpha, &tag))
        return AVERROR(EINVAL);
    if (status) {
        av_log(codec, AV_LOG_ERROR, errors[status], codec->profile);
        return AVERROR(EINVAL);
    }
    codec->profile = profile;
    if (automatic)
        av_log(codec, AV_LOG_INFO, "encoding with ProRes %s profile\n", names[ctx->pixel]);
    if (edge) {
        ctx->edge[0] = av_malloc(edge);
        if (!ctx->edge[0]) return AVERROR(ENOMEM);
        ctx->edge[1] = ctx->edge[0] + AW_TILE_BYTES;
        ctx->edge[2] = ctx->edge[1] + (edge - AW_TILE_BYTES) / 2;
    }
    if (alpha) {
        ctx->alpha = av_malloc(alpha);
        if (!ctx->alpha) return AVERROR(ENOMEM);
        codec->bits_per_coded_sample = 32;
    }
    codec->codec_tag = tag;
    return vive_prores_aw_quantizers((uint8_t *)ctx->luma, sizeof(ctx->luma),
                                     (uint8_t *)ctx->chroma, sizeof(ctx->chroma),
                                     ctx->scan, sizeof(ctx->scan), profile, HAVE_BIGENDIAN,
                                     ctx->interlaced) ? 0 : AVERROR_BUG;
}

static int prores_encode_frame(AVCodecContext *codec, AVPacket *pkt,
                               const AVFrame *frame, int *got_packet)
{
    ProresContext *ctx = codec->priv_data;
    ViveAWJob job;
    uint64_t capacity, size;
    if (!vive_prores_aw_capacity(codec->width, codec->height, FF_INPUT_BUFFER_MIN_SIZE, &capacity))
        return AVERROR(EINVAL);
    int ret = ff_alloc_packet(codec, pkt, capacity);
    if (ret < 0) return ret;
    job.codec = codec;
    job.frame = frame;
    if (!vive_prores_aw_encode((uintptr_t)&job, pkt->data, pkt->size, (const uint8_t *)ctx->vendor, 4,
                               codec->width, codec->height, codec->profile, ctx->pixel, ctx->interlaced,
                               !!(frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST),
                               !!(frame->flags & AV_FRAME_FLAG_INTERLACED),
                               frame->color_primaries, frame->color_trc, frame->colorspace, &size))
        return AVERROR_BUG;
    pkt->size = size;
    *got_packet = 1;
    return 0;
}

static av_cold int prores_encode_close(AVCodecContext *codec)
{
    ProresContext *ctx = codec->priv_data;
    av_freep(&ctx->edge[0]);
    av_freep(&ctx->alpha);
    return 0;
}
