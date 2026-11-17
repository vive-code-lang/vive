/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "state.h"
#include "libavutil/avassert.h"
#ifdef VIVE_RV34_VECTORS_LOCAL
#include VIVE_RV34_VECTORS_LOCAL
#else
#include "rv34_vectors.h"
#endif

bool ff_vive_rv34_mv_load(uint64_t ctx, uint64_t list, uint64_t at, uint64_t *x, uint64_t *y)
{
    const MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    const int16_t *v = list == 2 ? s->next_pic.motion_val[0][at] : s->cur_pic.motion_val[list][at];
    *x = v[0];
    *y = v[1];
    return true;
}

bool ff_vive_rv34_mv_store(uint64_t ctx, uint64_t list, uint64_t at, uint64_t x, uint64_t y)
{
    MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    s->cur_pic.motion_val[list][at][0] = x;
    s->cur_pic.motion_val[list][at][1] = y;
    return true;
}

bool ff_vive_rv34_mv_mask(uint64_t ctx, uint64_t dir, uint64_t *mask)
{
    const MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    *mask = s->cur_pic.mb_type[s->mb_x + s->mb_y * s->mb_stride] &
            (dir ? MB_TYPE_BACKWARD_MV : MB_TYPE_FORWARD_MV);
    return true;
}

bool ff_vive_rv34_mv_next(uint64_t ctx, uint64_t *zero, uint64_t *split)
{
    const MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    unsigned flags = s->next_pic.mb_type[s->mb_x + s->mb_y * s->mb_stride];
    *zero = IS_INTRA(flags) || IS_SKIP(flags);
    *split = IS_16X8(flags) || IS_8X16(flags) || IS_8X8(flags);
    return true;
}

bool ff_vive_rv34_mv_await(uint64_t ctx, uint64_t row)
{
    const MpegEncContext *s = &((RV34DecContext *)(uintptr_t)ctx)->s;
    if (HAVE_THREADS && (s->avctx->active_thread_type & FF_THREAD_FRAME))
        ff_thread_progress_await(&s->next_pic.ptr->progress, row);
    return true;
}

bool ff_vive_rv34_mv_render(uint64_t ctx, uint64_t mode, uint64_t kind, uint64_t x, uint64_t y,
                            uint64_t offset, uint64_t w, uint64_t h, uint64_t dir)
{
    RV34DecContext *r = (RV34DecContext *)(uintptr_t)ctx;
    if (!mode)
        rv34_mc_1mv(r, kind, x, y, offset, w, h, dir);
    else if (mode == 1)
        rv34_mc_2mv(r, kind);
    else
        rv34_mc_2mv_skip(r);
    return true;
}

static int rv34_decode_mv(RV34DecContext *r, int block_type)
{
    MpegEncContext *s = &r->s;
    uint8_t state[24] = {0};
    uint64_t fault;
    const size_t span = get_bits_bytesize(&r->gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE;
    vive_ff_load_bits(state, &r->gb);
    av_assert0(vive_rv34_mv_syntax(r->gb.buffer, span, state, sizeof(state), (uint8_t *)r->dmv,
                                  sizeof(r->dmv), block_type, HAVE_BIGENDIAN, &fault));
    vive_ff_store_bits(&r->gb, state);
    if (fault)
        return AVERROR_INVALIDDATA;
    av_assert0(vive_rv34_mv_fields((uintptr_t)r, (const uint8_t *)r->avail_cache, sizeof(r->avail_cache),
               (uint8_t *)r->dmv, sizeof(r->dmv), block_type, s->mb_x, s->mb_y, s->mb_width,
               s->b8_stride, r->rv30, s->pict_type == AV_PICTURE_TYPE_P, r->mv_weight1,
               r->mv_weight2, HAVE_BIGENDIAN));
    return 0;
}
