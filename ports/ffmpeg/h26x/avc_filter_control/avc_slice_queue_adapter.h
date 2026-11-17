/* SPDX-License-Identifier: LGPL-2.1-or-later */
static inline H264Context *vafq_context(uint64_t ctx)
{
    return (H264Context *)(uintptr_t)ctx;
}

bool vafq_next(uint64_t ctx, uint64_t index, uint64_t value)
{
    vafq_context(ctx)->slice_ctx[index].next_slice_idx = value;
    return true;
}

bool vafq_admit(uint64_t ctx, uint64_t last)
{
    H264Context *h = vafq_context(ctx);
    av_assert0(h->slice_ctx[last].mb_y < h->mb_height);
    return true;
}

bool vafq_origin(uint64_t ctx, uint64_t index, uint64_t *x, uint64_t *y)
{
    H264SliceContext *sl = &vafq_context(ctx)->slice_ctx[index];
    *x = sl->mb_x;
    *y = sl->mb_y;
    return true;
}

bool vafq_clear(uint64_t ctx)
{
    vafq_context(ctx)->postpone_filter = 0;
    return true;
}

bool vafq_single(uint64_t ctx, uint64_t *status)
{
    H264Context *h = vafq_context(ctx);
    *status = decode_slice(h->avctx, h->slice_ctx);
    return true;
}

bool vafq_parallel(uint64_t ctx, uint64_t count)
{
    H264Context *h = vafq_context(ctx);
    h->avctx->execute(h->avctx, decode_slice, h->slice_ctx, NULL, count, sizeof(*h->slice_ctx));
    return true;
}

bool vafq_master(uint64_t ctx, uint64_t index)
{
    H264Context *h = vafq_context(ctx);
    h->mb_y = h->slice_ctx[index].mb_y;
    return true;
}

bool vafq_delayed(uint64_t ctx, uint64_t *yes)
{
    *yes = vafq_context(ctx)->postpone_filter;
    return true;
}

bool vafq_rectangle(uint64_t ctx, uint64_t index, uint64_t *x, uint64_t *y,
                    uint64_t *endx, uint64_t *endy)
{
    H264SliceContext *sl = &vafq_context(ctx)->slice_ctx[index];
    *x = sl->resync_mb_x;
    *y = sl->resync_mb_y;
    *endx = sl->mb_x;
    *endy = sl->mb_y;
    return true;
}

bool vafq_filter(uint64_t ctx, uint64_t index, uint64_t y, uint64_t start, uint64_t end)
{
    H264Context *h = vafq_context(ctx);
    H264SliceContext *sl = &h->slice_ctx[index];
    sl->mb_y = y;
    loop_filter(h, sl, start, end);
    return true;
}

bool vafq_consumed(uint64_t ctx)
{
    vafq_context(ctx)->nb_slice_ctx_queued = 0;
    return true;
}

static int ff_vive_slice_queue(H264Context *h)
{
    uint64_t status;
    if (!vive_avc_slice_queue((uintptr_t)h, h->nb_slice_ctx_queued, h->mb_width, h->mb_height,
                              h->avctx->hwaccel != NULL, !!FIELD_OR_MBAFF_PICTURE(h), &status))
        return AVERROR_BUG;
    return (int)status;
}
