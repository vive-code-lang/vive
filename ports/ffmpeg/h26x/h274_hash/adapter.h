/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_h274_hash.h"

typedef struct FFVivePictureHashJob {
    H274HashContext **slot, *ctx;
    const H274SEIPictureHash *hash;
    const AVFrame *frame;
    const AVPixFmtDescriptor *desc;
} FFVivePictureHashJob;

static FFVivePictureHashJob *h274_job(uint64_t job)
{
    return (FFVivePictureHashJob *)(uintptr_t)job;
}

bool ff_vive_h274_hash_state(uint64_t job, uint64_t *exists, uint64_t *kind, uint64_t *digest)
{
    H274HashContext *s = h274_job(job)->ctx;
    *exists = !!s;
    *kind = s ? (int64_t)s->type : 0;
    *digest = s && s->ctx;
    return true;
}

bool ff_vive_h274_hash_alloc(uint64_t job, uint64_t *ok)
{
    FFVivePictureHashJob *j = h274_job(job);
    *j->slot = j->ctx = av_mallocz(sizeof(*j->ctx));
    *ok = !!j->ctx;
    return true;
}

bool ff_vive_h274_hash_type(uint64_t job, uint64_t type)
{
    h274_job(job)->ctx->type = (int)type;
    return true;
}

bool ff_vive_h274_hash_alloc_digest(uint64_t job, uint64_t *ok)
{
    H274HashContext *s = h274_job(job)->ctx;
    s->ctx = av_md5_alloc();
    *ok = !!s->ctx;
    return true;
}

bool ff_vive_h274_hash_drop_digest(uint64_t job)
{
    av_freep(&h274_job(job)->ctx->ctx);
    return true;
}

bool ff_vive_h274_hash_drop_scratch(uint64_t job)
{
#if HAVE_BIGENDIAN
    av_freep(&h274_job(job)->ctx->buf);
#endif
    return true;
}

bool ff_vive_h274_hash_drop(uint64_t job)
{
    FFVivePictureHashJob *j = h274_job(job);
    av_freep(j->slot);
    j->ctx = NULL;
    return true;
}

bool ff_vive_h274_hash_types(uint64_t job, uint64_t *actual, uint64_t *expected)
{
    const FFVivePictureHashJob *j = h274_job(job);
    *actual = (int64_t)j->ctx->type;
    *expected = j->hash->hash_type;
    return true;
}

bool ff_vive_h274_hash_format(uint64_t job, uint64_t *known, uint64_t *components,
                              uint64_t *shift_x, uint64_t *shift_y)
{
    FFVivePictureHashJob *j = h274_job(job);
    j->desc = av_pix_fmt_desc_get(j->frame->format);
    *known = !!j->desc;
    *components = j->desc ? j->desc->nb_components : 0;
    *shift_x = j->desc ? j->desc->log2_chroma_w : 0;
    *shift_y = j->desc ? j->desc->log2_chroma_h : 0;
    return true;
}

bool ff_vive_h274_hash_shift(uint64_t job, uint64_t plane, uint64_t *shift)
{
    *shift = h274_job(job)->desc->comp[plane].step - 1;
    return true;
}

bool ff_vive_h274_hash_reserve(uint64_t job, uint64_t *ok)
{
#if HAVE_BIGENDIAN
    const FFVivePictureHashJob *j = h274_job(job);
    const int *line = j->frame->linesize;
    av_fast_malloc(&j->ctx->buf, (unsigned *)&j->ctx->buf_size, FFMAX3(line[0], line[1], line[2]));
    *ok = !!j->ctx->buf;
#else
    *ok = true;
#endif
    return true;
}

/* A negative linesize walks downwards from the last logical row. Expose
 * exactly the row extents and intervening gaps as one borrowed byte view. */
typedef struct FFViveHashPlane {
    const uint8_t *data;
    size_t size, first;
    ptrdiff_t stride;
    uint8_t *scratch;
    size_t scratch_size;
} FFViveHashPlane;

static FFViveHashPlane h274_plane(const FFVivePictureHashJob *j, int plane,
                                 size_t w, size_t h, unsigned shift)
{
    ptrdiff_t stride = w && h ? j->frame->linesize[plane] : 0;
    size_t tail = h ? (h - 1) * (stride < 0 ? -stride : stride) : 0;
    size_t first = stride < 0 ? tail : 0;
    const uint8_t *row = j->frame->data[plane];
    FFViveHashPlane view = { .data = first && row ? row - first : row,
                             .size = h && w ? tail + (w << shift) : 0,
                             .first = first, .stride = stride };
#if HAVE_BIGENDIAN
    view.scratch = j->ctx->buf;
    view.scratch_size = j->ctx->buf_size;
#endif
    return view;
}

bool ff_vive_h274_hash_md5(uint64_t job, uint64_t i, uint64_t w, uint64_t h,
                           uint64_t shift, uint64_t big, uint64_t *matched)
{
    FFVivePictureHashJob *j = h274_job(job);
    FFViveHashPlane p = h274_plane(j, i, w, h, shift);
    uint8_t digest[16];
    return vive_h274_plane_md5(p.data, p.size, j->hash->md5[i], sizeof(digest),
                               (uint8_t *)j->ctx->ctx, av_md5_size, p.scratch, p.scratch_size, digest,
                               sizeof(digest), p.first, p.stride, w, h, shift, big, matched);
}

bool ff_vive_h274_hash_crc(uint64_t job, uint64_t i, uint64_t w, uint64_t h, uint64_t shift,
                           uint64_t big, uint64_t *actual, uint64_t *expected)
{
    FFVivePictureHashJob *j = h274_job(job);
    FFViveHashPlane p = h274_plane(j, i, w, h, shift);
    *expected = j->hash->crc[i];
    return vive_h274_plane_crc(p.data, p.size, p.scratch, p.scratch_size,
                               p.first, p.stride, w, h, shift, big, actual);
}

bool ff_vive_h274_hash_sum(uint64_t job, uint64_t i, uint64_t w, uint64_t h, uint64_t shift,
                           uint64_t *actual, uint64_t *expected)
{
    FFVivePictureHashJob *j = h274_job(job);
    FFViveHashPlane p = h274_plane(j, i, w, h, shift);
    *expected = av_le2ne32(j->hash->checksum[i]);
    return vive_h274_plane_sum(p.data, p.size, p.first, p.stride, w, h, shift, actual);
}

void ff_h274_hash_freep(H274HashContext **ctx)
{
    FFVivePictureHashJob j = { .slot = ctx, .ctx = *ctx };
    vive_h274_hash_close((uintptr_t)&j);
}

int ff_h274_hash_init(H274HashContext **slot, const int type)
{
    FFVivePictureHashJob j = { .slot = slot, .ctx = slot ? *slot : NULL };
    uint64_t status;
    return vive_h274_hash_init((uintptr_t)&j, !!slot, (int64_t)type, (int64_t)AVERROR(EINVAL),
                               (int64_t)AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}

int ff_h274_hash_verify(H274HashContext *ctx, const H274SEIPictureHash *hash,
                        const AVFrame *frame, const int width, const int height)
{
    FFVivePictureHashJob j = { .ctx = ctx, .hash = hash, .frame = frame };
    uint64_t status;
    return vive_h274_hash_verify((uintptr_t)&j, ctx && hash && frame, FFMAX(width, 0), FFMAX(height, 0),
                                 HAVE_BIGENDIAN, (int64_t)AVERROR(EINVAL), (int64_t)AVERROR_INVALIDDATA,
                                 (int64_t)AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
