/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_FILTER_SLICE_LOCAL
#include VIVE_AVC_FILTER_SLICE_LOCAL
#else
#include <vive_avc_filter_slice.h>
#endif

typedef struct AVCBorderCopy {
    H264SliceContext *sl;
    const uint8_t *source[3];
} AVCBorderCopy;

bool vafs_copy_border(uint64_t ctx, uint64_t bank, uint64_t plane, uint64_t offset,
                      uint64_t at, uint64_t width)
{
    AVCBorderCopy *copy = (AVCBorderCopy *)(uintptr_t)ctx;
    uint8_t *dst = copy->sl->top_borders[bank][copy->sl->mb_x] + at;
    return vive_avc_border_copy(copy->source[plane] + (ptrdiff_t)offset, width, dst, width);
}

static av_always_inline void backup_mb_border(const H264Context *h, H264SliceContext *sl,
                                              const uint8_t *y, const uint8_t *cb, const uint8_t *cr,
                                              int stride, int uvstride, int simple)
{
    AVCBorderCopy copy = { sl, { y, cb, cr } };
    vive_avc_border((uintptr_t)&copy, simple, !!FRAME_MBAFF(h), sl->mb_y & 1,
                    !!MB_MBAFF(sl), h->pixel_shift, CHROMA(h),
                    !!(CONFIG_GRAY && (h->flags & AV_CODEC_FLAG_GRAY)), stride, uvstride);
}

typedef struct AVCFilterRow {
    const H264Context *h;
    H264SliceContext *sl;
    uint8_t *dest[3];
    int old_type;
} AVCFilterRow;

static inline AVCFilterRow *vafs_row(uint64_t ctx)
{
    return (AVCFilterRow *)(uintptr_t)ctx;
}

bool vafs_kind(uint64_t ctx, uint64_t xy, uint64_t *kind, uint64_t *interlaced)
{
    uint32_t type = vafs_row(ctx)->h->cur_pic.mb_type[xy];
    *kind = type;
    *interlaced = !!IS_INTERLACED(type);
    return true;
}

bool vafs_set_field(uint64_t ctx, uint64_t field)
{
    H264SliceContext *sl = vafs_row(ctx)->sl;
    sl->mb_mbaff = sl->mb_field_decoding_flag = field;
    return true;
}

bool vafs_position(uint64_t ctx, uint64_t x, uint64_t y, uint64_t xy, uint64_t luma,
                   uint64_t chroma, uint64_t stride, uint64_t uvstride)
{
    AVCFilterRow *r = vafs_row(ctx);
    H264SliceContext *sl = r->sl;
    AVFrame *frame = r->h->cur_pic.f;
    sl->mb_x = x;
    sl->mb_y = y;
    sl->mb_xy = xy;
    sl->mb_linesize = stride;
    sl->mb_uvlinesize = uvstride;
    r->dest[0] = frame->data[0] + (ptrdiff_t)luma;
    for (int i = 1; i < 3; i++)
        r->dest[i] = frame->data[i] ? frame->data[i] + (ptrdiff_t)chroma : NULL;
    return true;
}

bool vafs_backup(uint64_t ctx)
{
    AVCFilterRow *r = vafs_row(ctx);
    backup_mb_border(r->h, r->sl, r->dest[0], r->dest[1], r->dest[2],
                     r->sl->mb_linesize, r->sl->mb_uvlinesize, 0);
    return true;
}

static int fill_filter_caches(const H264Context *h, H264SliceContext *sl, int mb_type);

bool vafs_caches(uint64_t ctx, uint64_t kind, uint64_t *skip)
{
    AVCFilterRow *r = vafs_row(ctx);
    *skip = fill_filter_caches(r->h, r->sl, kind);
    return true;
}

bool vafs_quant(uint64_t ctx, uint64_t xy, uint64_t *qp)
{
    *qp = vafs_row(ctx)->h->cur_pic.qscale_table[xy];
    return true;
}

bool vafs_set_qp(uint64_t ctx, uint64_t qp)
{
    AVCFilterRow *r = vafs_row(ctx);
    r->sl->chroma_qp[0] = get_chroma_qp(r->h->ps.pps, 0, qp);
    r->sl->chroma_qp[1] = get_chroma_qp(r->h->ps.pps, 1, qp);
    return true;
}

#define AVC_FILTER_MB(adapter, call) \
bool adapter(uint64_t ctx) \
{ \
    AVCFilterRow *r = vafs_row(ctx); \
    H264SliceContext *sl = r->sl; \
    call(r->h, sl, sl->mb_x, sl->mb_y, r->dest[0], r->dest[1], r->dest[2], \
         sl->mb_linesize, sl->mb_uvlinesize); \
    return true; \
}
AVC_FILTER_MB(vafs_filter_mbaff, ff_h264_filter_mb)
AVC_FILTER_MB(vafs_filter_frame, ff_h264_filter_mb_fast)
#undef AVC_FILTER_MB

bool vafs_finish(uint64_t ctx, uint64_t x, uint64_t y)
{
    AVCFilterRow *r = vafs_row(ctx);
    r->sl->slice_type = r->old_type;
    r->sl->mb_x = x;
    r->sl->mb_y = y;
    return true;
}

static void loop_filter(const H264Context *h, H264SliceContext *sl, int start, int end)
{
    AVCFilterRow r = { .h = h, .sl = sl, .old_type = sl->slice_type };
    vive_avc_slice_filter((uintptr_t)&r, start, end, sl->mb_y, h->mb_stride, h->pixel_shift,
                          CHROMA(h), h->chroma_y_shift, !!FRAME_MBAFF(h), !!MB_FIELD(sl),
                          sl->linesize, sl->uvlinesize, h->postpone_filter,
                          sl->deblocking_filter, sl->qscale);
}
