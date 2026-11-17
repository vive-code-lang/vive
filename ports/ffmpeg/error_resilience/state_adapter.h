/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "state_api.h"

static ERContext *ver_context(uint64_t raw) { return (ERContext *)(uintptr_t)raw; }

bool veres_map(uint64_t h, uint64_t cells)
{
    ERContext *s = ver_context(h);
    s->error_status_table = av_mallocz(cells);
    return s->error_status_table != NULL;
}
bool veres_work(uint64_t h, uint64_t cells)
{
    ERContext *s = ver_context(h);
    s->er_temp_buffer = av_malloc_array(cells, 4 * sizeof(int) + 1);
    return s->er_temp_buffer != NULL;
}
bool veres_sad(uint64_t h)
{
    ERContext *s = ver_context(h);
    MECmpContext mecc;
    ff_me_cmp_init(&mecc, s->avctx);
    s->sad = mecc.sad[0];
    return true;
}
bool veres_count_init(uint64_t h, uint64_t n)
{
    atomic_init(&ver_context(h)->error_count, (int32_t)n);
    return true;
}
bool veres_count_add(uint64_t h, uint64_t delta)
{
    atomic_fetch_add(&ver_context(h)->error_count, (int32_t)delta);
    return true;
}
bool veres_count_store(uint64_t h, uint64_t n)
{
    atomic_store(&ver_context(h)->error_count, (int32_t)n);
    return true;
}
bool veres_count_load(uint64_t h, uint64_t *n)
{
    *n = (uint32_t)atomic_load(&ver_context(h)->error_count);
    return true;
}
bool veres_occurred(uint64_t h, uint64_t v) { ver_context(h)->error_occurred = v; return true; }
bool veres_slice_error(uint64_t h)
{
    av_log(ver_context(h)->avctx, AV_LOG_ERROR, "internal error, slice end before start\n");
    return true;
}

av_cold int ff_er_init(ERContext *s)
{
    uint64_t result;
    return vive_er_init((uintptr_t)s, s->mb_stride, s->mb_height, (uint32_t)AVERROR(ENOMEM), &result)
        ? (int32_t)result : AVERROR_BUG;
}

static void set_mv_strides(ERContext *s, ptrdiff_t *mv_step, ptrdiff_t *stride)
{
    uint64_t step, pitch;
    /* The AVC caller requires quarter-sample motion. */
    av_assert0(vive_er_motion_geometry(s->avctx->codec_id == AV_CODEC_ID_H264, s->quarter_sample,
                                       s->mb_width, s->b8_stride, &step, &pitch));
    *mv_step = step;
    *stride = pitch;
}

static int er_supported(ERContext *s)
{
    uint64_t yes;
    vive_er_supported(!!s->avctx->hwaccel, !!s->cur_pic.f, s->cur_pic.field_picture, &yes);
    return yes;
}

void ff_er_frame_start(ERContext *s)
{
    size_t n = s->error_status_table ? (size_t)s->mb_stride * s->mb_height : 0;
    vive_er_start((uintptr_t)s, s->error_status_table, n, s->avctx->error_concealment, s->mb_num);
}

void ff_er_add_slice(ERContext *s, int sx, int sy, int ex, int ey, int status)
{
    size_t map = s->mb_index2xy ? ((size_t)s->mb_num + 1) * sizeof(*s->mb_index2xy) : 0;
    size_t cells = s->error_status_table ? (size_t)s->mb_stride * s->mb_height : 0;
    vive_er_add_slice((uintptr_t)s, (const uint8_t *)s->mb_index2xy, map, s->error_status_table,
                      cells, s->mb_width, s->mb_num, (uint32_t)sx, (uint32_t)sy,
                      (uint32_t)ex, (uint32_t)ey, (uint32_t)status, !!s->avctx->hwaccel,
                      s->avctx->error_concealment, s->avctx->active_thread_type & FF_THREAD_SLICE,
                      er_supported(s), (uint32_t)s->avctx->skip_top, HAVE_BIGENDIAN);
}
