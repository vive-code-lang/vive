/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_AW_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    ProresContext *options;
    AVPacket *packet;
    const AVFrame *frame;
    int *got;
    VivePlaneView planes[4];
    DECLARE_ALIGNED(32, int16_t, tile)[2048];
    DECLARE_ALIGNED(32, int16_t, coefficients)[3][2048];
} AWEncode;

static inline size_t aw_span(const VivePlaneView *plane)
{
    return (plane->rows - 1) * FFABS((int64_t)plane->stride) + plane->width;
}

static inline bool aw_disjoint(AWEncode *s, const uint8_t *data, size_t bytes)
{
    for (unsigned i = 0; i < 3 + s->options->need_alpha; ++i) {
        const VivePlaneView *p = &s->planes[i];
        FFViveOverlapView overlap = ff_vive_overlap_view((const uint8_t *)p->low, aw_span(p), data, bytes);
        if (overlap.shared && !vive_byte_rows_readable((uintptr_t)p->top - p->low, overlap.before,
            overlap.before + overlap.shared, overlap.after, p->width, p->rows, (int64_t)p->stride))
            return false;
    }
    return true;
}

static inline bool ff_aw_input(uint64_t job, uint64_t plane, uint64_t width, uint64_t height)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    return ff_vive_project_plane(&s->planes[plane], s->frame, plane, width, height, VIVE_PLANE_READ);
}

static inline bool ff_aw_acquire(uint64_t job, uint64_t bytes, uint64_t *error)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    AVCodecInternal *i = s->ctx->internal;
    int ret = AVERROR_INVALIDDATA;
    if (!i->byte_buffer || aw_disjoint(s, i->byte_buffer, FFMIN(bytes + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size)))
        ret = ff_alloc_packet(s->ctx, s->packet, bytes);
    if (ret >= 0)
        return true;
    *error = (int64_t)ret;
    return false;
}

static inline bool ff_aw_header(uint64_t job, uint64_t field)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    int profile = s->ctx->profile;
    return aw_disjoint(s, s->packet->data, (size_t)s->packet->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           vive_aw_frame_header(s->packet->data, s->packet->size, (const uint8_t *)s->options->vendor, 4,
                                QMAT_LUMA[profile], 64, QMAT_CHROMA[profile], 64, s->ctx->width, s->ctx->height,
                                s->options->is_422, field, s->options->need_alpha, s->frame->color_primaries,
                                s->frame->color_trc, s->frame->colorspace);
}

static inline bool ff_aw_dct(uint64_t job, uint64_t plane, uint64_t block, uint64_t x, uint64_t y, uint64_t pitch)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    int16_t *target = s->coefficients[plane] + 64 * block;
    if (!vive_byte_blit_rows((const uint8_t *)s->tile, pitch * 16, (uint8_t *)target, 128,
                             y * pitch + x * 2, pitch, 0, 16, 16, 8))
        return false;
    s->options->fdsp.fdct(target);
    return true;
}

static inline bool ff_aw_gather(uint64_t job, uint64_t plane, uint64_t x, uint64_t y, uint64_t mb, uint64_t field)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    const VivePlaneView *p = &s->planes[plane];
    int sub = (plane == 1 || plane == 2) && s->options->is_422;
    unsigned width = mb << (4 - sub);
    return vive_aw_gather((const uint8_t *)p->low, aw_span(p), (uint8_t *)s->tile, width * 32,
                          (uintptr_t)p->top - p->low, (int64_t)p->stride, p->width >> 1, p->rows,
                          x << (4 - sub), y << 4, width, field, plane == 3, HAVE_BIGENDIAN) &&
           (plane == 3 || vive_aw_transform(job, plane, mb, s->options->is_422));
}

static inline bool ff_aw_plane(uint64_t job, uint64_t plane, uint64_t mb, uint64_t qp, uint64_t at, uint64_t *written)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    unsigned blocks = mb << (2 - (plane && s->options->is_422));
    const uint8_t *qmat = plane ? QMAT_CHROMA[s->ctx->profile] : QMAT_LUMA[s->ctx->profile];
    return at <= (size_t)s->packet->size &&
           vive_aw_coefficients((uint8_t *)s->coefficients[plane], blocks * 128, qmat, 64, s->options->scantable, 64,
                                s->packet->data + at, s->packet->size - at, blocks, qp, HAVE_BIGENDIAN, written);
}

static inline bool ff_aw_alpha(uint64_t job, uint64_t mb, uint64_t at, uint64_t *written)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    return at <= (size_t)s->packet->size &&
           vive_aw_alpha((uint8_t *)s->tile, mb * 512, s->packet->data + at, s->packet->size - at, HAVE_BIGENDIAN, written);
}

static inline bool ff_aw_slice_header(uint64_t job, uint64_t at, uint64_t qp, uint64_t y, uint64_t u, uint64_t v)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    return at <= (size_t)s->packet->size &&
           vive_aw_slice_header(s->packet->data + at, s->packet->size - at, s->options->need_alpha, qp, y, u, v);
}
static inline bool ff_aw_picture_header(uint64_t job, uint64_t at, uint64_t size, uint64_t slices)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    return at <= (size_t)s->packet->size && vive_aw_picture_header(s->packet->data + at, s->packet->size - at, size, slices);
}
static inline bool ff_aw_store(uint64_t job, uint64_t at, uint64_t bytes, uint64_t value)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    return vive_aw_store_size(s->packet->data, s->packet->size, at, bytes, value);
}
static inline bool ff_aw_publish(uint64_t job, uint64_t size)
{
    AWEncode *s = (AWEncode *)(uintptr_t)job;
    s->packet->size = size;
    *s->got = 1;
    return true;
}
static inline bool ff_aw_discard(uint64_t job)
{
    av_packet_unref(((AWEncode *)(uintptr_t)job)->packet);
    return true;
}

static int prores_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    ProresContext *options = ctx->priv_data;
    AWEncode s;
    s.ctx = ctx;
    s.options = options;
    s.packet = packet;
    s.frame = frame;
    s.got = got;
    unsigned field = !options->is_interlaced ? 0 :
                     (frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST) || !(frame->flags & AV_FRAME_FLAG_INTERLACED) ? 1 : 2;
    uint64_t code;
    return vive_aw_encode_frame((uintptr_t)&s, ctx->width, ctx->height, ctx->profile, options->is_422,
                                options->need_alpha, field, FF_INPUT_BUFFER_MIN_SIZE, AVERROR_INVALIDDATA,
                                &code) ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold int prores_encode_init(AVCodecContext *ctx)
{
    ProresContext *s = ctx->priv_data;
    int mode = ctx->pix_fmt == AV_PIX_FMT_YUV422P10 ? 1 : ctx->pix_fmt == AV_PIX_FMT_YUV444P10 ? 2 :
               ctx->pix_fmt == AV_PIX_FMT_YUVA444P10 ? 3 : 0;
    uint64_t profile;
    if (!vive_aw_configure(ctx->width, ctx->height, mode, ctx->profile, ctx->profile != AV_PROFILE_UNKNOWN, strlen(s->vendor), &profile))
        return AVERROR(EINVAL);
    ctx->bits_per_raw_sample = 10;
    ctx->profile = profile;
    ctx->codec_tag = AV_RL32((const uint8_t *)profiles[profile].name);
    s->is_422 = mode == 1;
    s->need_alpha = mode == 3;
    if (s->need_alpha)
        ctx->bits_per_coded_sample = 32;
    s->is_interlaced = !!(ctx->flags & AV_CODEC_FLAG_INTERLACED_DCT);
    s->scantable = s->is_interlaced ? ff_prores_interlaced_scan : ff_prores_progressive_scan;
    ff_fdctdsp_init(&s->fdsp, ctx);
    return 0;
}

static av_cold int prores_encode_close(AVCodecContext *ctx)
{
    return 0;
}
