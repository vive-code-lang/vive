/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_KS_BODY
#define VIVE_PLANE_ROWS vive_byte_rows_within
#define VIVE_PLANE_ROWS_LOCAL
#include "vive_filter_view.h"
#include "overlap_view.h"
#include "libavcodec/internal.h"
#include <stdatomic.h>

typedef struct KSFrame KSFrame;
typedef struct {
    KSFrame *frame;
    ProresThreadData *thread;
    int16_t (*blocks)[64 * 4 * MAX_MBS_PER_SLICE];
    DECLARE_ALIGNED(32, uint16_t, tile)[16 * 16 * MAX_MBS_PER_SLICE];
    uint16_t matrix[2][64];
    unsigned matrix_quant;
    uint32_t rates[TRELLIS_WIDTH], errors[TRELLIS_WIDTH];
} KSBlocks;

struct KSFrame {
    AVCodecContext *av;
    ProresContext *ctx;
    AVPacket *packet;
    const AVFrame *input;
    int *got;
    int error, field;
    atomic_int thread_error;
    VivePlaneView planes[4];
    KSBlocks writer;
};

static inline size_t ks_span(const VivePlaneView *p)
{
    return (p->rows - 1) * FFABS((int64_t)p->stride) + p->width;
}

static inline bool ks_disjoint(const KSFrame *s, const uint8_t *data, size_t bytes)
{
    for (unsigned i = 0; i < s->ctx->num_planes; ++i) {
        const VivePlaneView *p = &s->planes[i];
        FFViveOverlapView o = ff_vive_overlap_view((const uint8_t *)p->low, ks_span(p), data, bytes);
        if (o.shared && !vive_byte_rows_readable((uintptr_t)p->top - p->low, o.before,
            o.before + o.shared, o.after, p->width, p->rows, (int64_t)p->stride))
            return false;
    }
    return true;
}

static inline bool ff_ks_input(uint64_t job, uint64_t plane, uint64_t width, uint64_t height)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    return ff_vive_project_plane(&s->planes[plane], s->input, plane, width, height, VIVE_PLANE_READ);
}

static inline bool ff_ks_acquire(uint64_t job, uint64_t bytes, uint64_t *error)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    AVCodecInternal *i = s->av->internal;
    int ret = AVERROR_INVALIDDATA;
    if (!i->byte_buffer || ks_disjoint(s, i->byte_buffer, FFMIN(bytes + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size)))
        ret = ff_alloc_packet(s->av, s->packet, bytes);
    if (ret >= 0)
        return true;
    *error = (int64_t)ret;
    return false;
}

static inline bool ks_reserve(KSFrame *s, uint64_t bytes)
{
    if (bytes <= (unsigned)s->packet->size)
        return true;
    if (bytes > INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE)
        return false;
    int ret = av_grow_packet(s->packet, bytes - s->packet->size);
    if (ret < 0) {
        s->error = ret;
        return false;
    }
    s->ctx->frame_size_upper_bound = FFMAX(s->ctx->frame_size_upper_bound, (int)bytes);
    return ks_disjoint(s, s->packet->data, bytes + AV_INPUT_BUFFER_PADDING_SIZE);
}

static inline bool ff_ks_header(uint64_t job, uint64_t field, uint64_t *end)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    ProresContext *c = s->ctx;
    return ks_disjoint(s, s->packet->data, (size_t)s->packet->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           vive_ks_frame_header(s->packet->data, s->packet->size, (const uint8_t *)c->vendor, 4,
                                c->quant_mat, 64, c->quant_chroma_mat, 64, s->av->width, s->av->height,
                                c->chroma_factor == CFACTOR_Y422, field, c->alpha_bits, c->quant_sel != QUANT_MAT_DEFAULT,
                                s->input->color_primaries, s->input->color_trc, s->input->colorspace, end);
}

static inline bool ff_ks_dct(uint64_t job, uint64_t plane, uint64_t block, uint64_t x, uint64_t y, uint64_t pitch)
{
    KSBlocks *q = (KSBlocks *)(uintptr_t)job;
    int16_t *dst = q->blocks[plane] + 64 * block;
    if (!vive_byte_blit_rows((const uint8_t *)q->tile, pitch * 16, (uint8_t *)dst, 128,
                             y * pitch + 2 * x, pitch, 0, 16, 16, 8))
        return false;
    q->frame->ctx->fdsp.fdct(dst);
    return true;
}

static inline bool ff_ks_prepare(uint64_t job, uint64_t plane, uint64_t x, uint64_t y, uint64_t mb)
{
    KSBlocks *q = (KSBlocks *)(uintptr_t)job;
    KSFrame *s = q->frame;
    const VivePlaneView *p = &s->planes[plane];
    bool sub = (plane == 1 || plane == 2) && s->ctx->chroma_factor == CFACTOR_Y422;
    unsigned width = mb << (4 - sub);
    uint8_t *tile = plane == 3 ? (uint8_t *)q->blocks[3] : (uint8_t *)q->tile;
    return vive_ks_gather_tile((const uint8_t *)p->low, ks_span(p), tile, width * 32,
                               (uintptr_t)p->top - p->low, (int64_t)p->stride, p->width / 2, p->rows,
                               x << (4 - sub), y << 4, width, s->field, plane == 3 ? s->ctx->alpha_bits : 0,
                               HAVE_BIGENDIAN) &&
           (plane == 3 || vive_ks_transform(job, plane, mb, s->ctx->chroma_factor == CFACTOR_Y422));
}

static inline const uint8_t *ks_matrix(KSBlocks *b, unsigned quant, unsigned plane)
{
    ProresContext *c = b->frame->ctx;
    if (c->force_quant || quant < MAX_STORED_Q) {
        unsigned q = c->force_quant ? 0 : quant;
        return (const uint8_t *)(plane ? c->quants_chroma[q] : c->quants[q]);
    }
    if (b->matrix_quant != quant) {
        if (!vive_ks_quant_matrix(c->quant_mat, 64, (uint8_t *)b->matrix[0], 128, quant, HAVE_BIGENDIAN) ||
            !vive_ks_quant_matrix(c->quant_chroma_mat, 64, (uint8_t *)b->matrix[1], 128, quant, HAVE_BIGENDIAN))
            return NULL;
        b->matrix_quant = quant;
    }
    return (const uint8_t *)b->matrix[!!plane];
}

static inline unsigned ks_blocks(const KSBlocks *b, unsigned plane, unsigned mb)
{
    return mb << (2 - (plane && b->frame->ctx->chroma_factor == CFACTOR_Y422));
}

static inline bool ff_ks_estimate(uint64_t job, uint64_t plane, uint64_t mb, uint64_t quant,
                                  uint64_t *rate, uint64_t *distortion)
{
    KSBlocks *b = (KSBlocks *)(uintptr_t)job;
    unsigned n = ks_blocks(b, plane, mb);
    const uint8_t *matrix = ks_matrix(b, quant, plane);
    return matrix && vive_ks_estimate_coefficients((const uint8_t *)b->blocks[plane], n * 128, matrix, 128,
                                                   b->frame->ctx->scantable, 64, n, HAVE_BIGENDIAN, rate, distortion);
}

static inline bool ff_ks_alpha_rate(uint64_t job, uint64_t mb, uint64_t *rate)
{
    KSBlocks *b = (KSBlocks *)(uintptr_t)job;
    return vive_ks_alpha_plane((const uint8_t *)b->blocks[3], mb * 512, NULL, 0, b->frame->ctx->alpha_bits,
                               HAVE_BIGENDIAN, 1, rate);
}

static inline bool ff_ks_record(uint64_t job, uint64_t quant, uint64_t rate, uint64_t score)
{
    KSBlocks *b = (KSBlocks *)(uintptr_t)job;
    if (quant >= TRELLIS_WIDTH || rate > INT_MAX || score > INT_MAX)
        return false;
    b->rates[quant] = rate;
    b->errors[quant] = score;
    return true;
}

static inline bool ff_ks_choose(uint64_t job, uint64_t col, uint64_t low, uint64_t high, uint64_t over,
                                uint64_t budget, uint64_t *best)
{
    KSBlocks *b = (KSBlocks *)(uintptr_t)job;
    _Static_assert(sizeof(struct TrellisNode) == 16 && offsetof(struct TrellisNode, score) == 12, "TrellisNode fields");
    if (col >= (unsigned)b->frame->ctx->slices_width)
        return false;
    return vive_ks_trellis((uint8_t *)(b->thread->nodes + col * TRELLIS_WIDTH),
                           2 * TRELLIS_WIDTH * sizeof(struct TrellisNode), (const uint8_t *)b->rates, sizeof(b->rates),
                           (const uint8_t *)b->errors, sizeof(b->errors), low, high, over,
                           col * TRELLIS_WIDTH, budget, HAVE_BIGENDIAN, best);
}

static inline bool ff_ks_traceback(uint64_t job, uint64_t row, uint64_t at)
{
    KSBlocks *b = (KSBlocks *)(uintptr_t)job;
    ProresContext *c = b->frame->ctx;
    size_t width = c->slices_width;
    return row < (unsigned)c->mb_height &&
           vive_ks_trace_quants((uint8_t *)b->thread->nodes, (width + 1) * TRELLIS_WIDTH * sizeof(struct TrellisNode),
                                (uint8_t *)(c->slice_q + row * width), width * sizeof(*c->slice_q),
                                width, at, HAVE_BIGENDIAN);
}

static int ks_rate_worker(AVCodecContext *av, void *arg, int row, int thread)
{
    KSFrame *s = arg;
    ProresContext *c = s->ctx;
    ProresThreadData *td = c->tdata + thread;
    KSBlocks b = { .frame = s, .thread = td, .blocks = td->blocks };
    if (vive_ks_rate_row((uintptr_t)&b, row, c->mb_width, c->mbs_per_slice,
                         c->profile_info->min_quant, c->profile_info->max_quant, c->bits_per_mb, c->num_planes))
        return 0;
    atomic_store_explicit(&s->thread_error, AVERROR_INVALIDDATA, memory_order_relaxed);
    return AVERROR_INVALIDDATA;
}

static inline bool ff_ks_plan(uint64_t job, uint64_t index, uint64_t field)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    s->field = field;
    s->ctx->cur_picture_idx = index;
    if (s->ctx->force_quant)
        return true;
    int ret = s->av->execute2(s->av, ks_rate_worker, s, NULL, s->ctx->mb_height);
    if (!ret)
        ret = atomic_load_explicit(&s->thread_error, memory_order_relaxed);
    s->error = ret;
    return ret >= 0;
}

static inline bool ff_ks_quant(uint64_t job, uint64_t index, uint64_t *quant)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    if (index >= (unsigned)s->ctx->slices_per_picture)
        return false;
    *quant = s->ctx->force_quant ? s->ctx->force_quant : s->ctx->slice_q[index];
    return *quant > 0 && *quant <= 128;
}

static inline bool ks_write(KSBlocks *b, unsigned plane, unsigned mb, unsigned q, uint8_t *dst, size_t limit, uint64_t *len)
{
    ProresContext *c = b->frame->ctx;
    if (plane == 3)
        return vive_ks_alpha_plane((const uint8_t *)b->blocks[3], mb * 512, dst, limit, c->alpha_bits, HAVE_BIGENDIAN, 0, len);
    unsigned blocks = ks_blocks(b, plane, mb);
    const uint8_t *matrix = ks_matrix(b, q, plane);
    return matrix && vive_ks_write_coefficients((const uint8_t *)b->blocks[plane], blocks * 128, matrix, 128,
                                                c->scantable, 64, dst, limit, blocks, HAVE_BIGENDIAN, len);
}

static inline bool ff_ks_emit(uint64_t job, uint64_t plane, uint64_t x, uint64_t y, uint64_t mb, uint64_t q,
                              uint64_t at, uint64_t *len)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    if (!ff_ks_prepare((uintptr_t)&s->writer, plane, x, y, mb) || !ks_reserve(s, at))
        return false;
    size_t limit = FFMIN(65535, s->packet->size - at);
    if (ks_write(&s->writer, plane, mb, q, s->packet->data + at, limit, len))
        return true;
    return limit < 65535 && ks_reserve(s, at + 65535) &&
           ks_write(&s->writer, plane, mb, q, s->packet->data + at, 65535, len);
}

static inline bool ff_ks_slice_header(uint64_t job, uint64_t at, uint64_t q, uint64_t y, uint64_t u, uint64_t v)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    return at <= (unsigned)s->packet->size && vive_ks_slice_header(s->packet->data + at, s->packet->size - at,
                                                                   s->ctx->num_planes, q, y, u, v);
}
static inline bool ff_ks_picture_header(uint64_t job, uint64_t at, uint64_t len, uint64_t slices, uint64_t mps)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    return at <= (unsigned)s->packet->size && vive_ks_picture_header(s->packet->data + at, s->packet->size - at, len, slices, mps);
}
static inline bool ff_ks_store(uint64_t job, uint64_t at, uint64_t width, uint64_t value)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    return vive_ks_store_size(s->packet->data, s->packet->size, at, width, value);
}
static inline bool ff_ks_publish(uint64_t job, uint64_t size)
{
    KSFrame *s = (KSFrame *)(uintptr_t)job;
    s->packet->size = size;
    *s->got = 1;
    return true;
}
static inline bool ff_ks_discard(uint64_t job)
{
    av_packet_unref(((KSFrame *)(uintptr_t)job)->packet);
    return true;
}

static int encode_frame(AVCodecContext *av, AVPacket *packet, const AVFrame *input, int *got)
{
    ProresContext *c = av->priv_data;
    KSFrame s = { .av = av, .ctx = c, .packet = packet, .input = input, .got = got };
    s.writer.frame = &s;
    s.writer.blocks = c->blocks;
    atomic_init(&s.thread_error, 0);
    unsigned field = c->pictures_per_frame == 1 ? 0 : (input->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST) ? 1 : 2;
    uint64_t status;
    if (!vive_ks_encode_frame((uintptr_t)&s, av->width, av->height, c->chroma_factor == CFACTOR_Y422,
                              c->alpha_bits, field, c->mb_width, c->mb_height, c->slices_width, c->mbs_per_slice,
                              c->frame_size_upper_bound, FF_INPUT_BUFFER_MIN_SIZE, AVERROR_INVALIDDATA, &status))
        return AVERROR_BUG;
    return s.error < 0 ? s.error : (int)(int64_t)status;
}
