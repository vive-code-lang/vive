/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/h264_slice.c, Copyright (c) 2003 Michael Niedermayer. */
#ifndef VIVE_AVC_DECODE_SLICE_ADAPTER_H
#define VIVE_AVC_DECODE_SLICE_ADAPTER_H
#ifdef VIVE_AVC_DECODE_SLICE_LOCAL
#include VIVE_AVC_DECODE_SLICE_LOCAL
#else
#include "vive_avc_decode_slice.h"
#endif

static inline H264SliceContext *vds_slice(uint64_t job)
{
    return (H264SliceContext *)(uintptr_t)job;
}

bool vds_start(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *rx, uint64_t *ry,
               uint64_t *next, uint64_t *filter)
{
    H264SliceContext *sl = vds_slice(job);
    *x = sl->mb_x;
    *y = sl->mb_y;
    *rx = sl->resync_mb_x;
    *ry = sl->resync_mb_y;
    *next = sl->next_slice_idx;
    *filter = sl->deblocking_filter;
    return true;
}

bool vds_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *count,
                  uint64_t *mbaff, uint64_t *field, uint64_t *bottom)
{
    const H264Context *h = vds_slice(job)->h264;
    *width = h->mb_width;
    *height = h->mb_height;
    *count = h->mb_num;
    *mbaff = !!FRAME_MBAFF(h);
    *field = !!FIELD_PICTURE(h);
    *bottom = h->picture_structure == PICT_BOTTOM_FIELD;
    return true;
}

bool vds_options(uint64_t job, uint64_t *cabac, uint64_t *postpone, uint64_t *complex_picture,
                 uint64_t *check_previous, uint64_t *truncated, uint64_t *aggressive)
{
    H264SliceContext *sl = vds_slice(job);
    const H264Context *h = sl->h264;
    *cabac = !!h->ps.pps->cabac;
    *postpone = !!h->postpone_filter;
    *complex_picture = h->picture_structure != PICT_FRAME || (CONFIG_GRAY && (h->flags & AV_CODEC_FLAG_GRAY));
    *check_previous = !(h->avctx->active_thread_type & FF_THREAD_SLICE) &&
                      h->picture_structure == PICT_FRAME && sl->er->error_status_table;
    *truncated = !!(h->workaround_bugs & FF_BUG_TRUNCATED);
    *aggressive = !!(h->avctx->err_recognition & AV_EF_AGGRESSIVE);
    return true;
}

bool vds_scratch(uint64_t job, uint64_t *status)
{
    H264SliceContext *sl = vds_slice(job);
    AVFrame *frame = sl->h264->cur_pic_ptr->f;
    sl->linesize = frame->linesize[0];
    sl->uvlinesize = frame->linesize[1];
    *status = alloc_scratch_buffers(sl, sl->linesize);
    return true;
}

bool vds_begin(uint64_t job, uint64_t filter, uint64_t complex)
{
    H264SliceContext *sl = vds_slice(job);
    const H264Context *h = sl->h264;
    sl->mb_skip_run = -1;
    av_assert0(h->block_offset[15] == (4 * ((scan8[15] - scan8[0]) & 7) << h->pixel_shift)
                                    + 4 * sl->linesize * ((scan8[15] - scan8[0]) >> 3));
    sl->deblocking_filter = filter;
    sl->is_complex = complex;
    return true;
}

bool vds_prev_complete(uint64_t job, uint64_t index, uint64_t *done)
{
    ERContext *er = vds_slice(job)->er;
    *done = (er->error_status_table[er->mb_index2xy[index]] & ~VP_START) == ER_MB_END;
    return true;
}

bool vds_mark_error(uint64_t job)
{
    vds_slice(job)->er->error_occurred = 1;
    return true;
}

bool vds_cabac_start(uint64_t job, uint64_t *status)
{
    H264SliceContext *sl = vds_slice(job);
    align_get_bits(&sl->gb);
    *status = ff_init_cabac_decoder(&sl->cabac, sl->gb.buffer + get_bits_count(&sl->gb)/8,
                                    (get_bits_left(&sl->gb) + 7)/8);
    return true;
}

bool vds_cabac_states(uint64_t job)
{
    H264SliceContext *sl = vds_slice(job);
    ff_h264_init_cabac_states(sl->h264, sl);
    return true;
}

bool vds_cabac_mb(uint64_t job, uint64_t *status)
{
    H264SliceContext *sl = vds_slice(job);
    *status = ff_h264_decode_mb_cabac(sl->h264, sl);
    return true;
}

bool vds_cavlc_mb(uint64_t job, uint64_t *status)
{
    H264SliceContext *sl = vds_slice(job);
    *status = ff_h264_decode_mb_cavlc(sl->h264, sl);
    return true;
}

bool vds_reconstruct(uint64_t job)
{
    H264SliceContext *sl = vds_slice(job);
    ff_h264_hl_decode_mb(sl->h264, sl);
    return true;
}

bool vds_xy(uint64_t job, uint64_t x, uint64_t y)
{
    H264SliceContext *sl = vds_slice(job);
    sl->mb_x = x;
    sl->mb_y = y;
    return true;
}

bool vds_cabac_end(uint64_t job, uint64_t *eos, uint64_t *remaining)
{
    CABACContext *c = &vds_slice(job)->cabac;
    *eos = get_cabac_terminate(c);
    *remaining = c->bytestream_end - c->bytestream;
    return true;
}

bool vds_cavlc_end(uint64_t job, uint64_t *remaining, uint64_t *skip_run)
{
    H264SliceContext *sl = vds_slice(job);
    *remaining = get_bits_left(&sl->gb);
    *skip_run = sl->mb_skip_run;
    return true;
}

bool vds_filter(uint64_t job, uint64_t start, uint64_t end)
{
    H264SliceContext *sl = vds_slice(job);
    loop_filter(sl->h264, sl, start, end);
    return true;
}

static int vds_neighbor_index(const H264SliceContext *sl, uint64_t above)
{
    return sl->mb_x + sl->mb_y * sl->h264->mb_stride - (above ? sl->h264->mb_stride : 1);
}

bool vds_neighbor(uint64_t job, uint64_t above, uint64_t *same)
{
    H264SliceContext *sl = vds_slice(job);
    *same = sl->h264->slice_table[vds_neighbor_index(sl, above)] == sl->slice_num;
    return true;
}

bool vds_interlaced(uint64_t job, uint64_t above, uint64_t *field)
{
    H264SliceContext *sl = vds_slice(job);
    *field = !!IS_INTERLACED(sl->h264->cur_pic.mb_type[vds_neighbor_index(sl, above)]);
    return true;
}

bool vds_field(uint64_t job, uint64_t flag)
{
    H264SliceContext *sl = vds_slice(job);
    sl->mb_mbaff = sl->mb_field_decoding_flag = flag;
    return true;
}

bool vds_draw(uint64_t job, uint64_t top, uint64_t lines)
{
    H264SliceContext *sl = vds_slice(job);
    ff_h264_draw_horiz_band(sl->h264, sl, top, lines);
    return true;
}

bool vds_can_report(uint64_t job, uint64_t *yes)
{
    const H264Context *h = vds_slice(job)->h264;
    *yes = !h->droppable && !h->er.error_occurred;
    return true;
}

bool vds_progress(uint64_t job, uint64_t last, uint64_t bottom)
{
    H264SliceContext *sl = vds_slice(job);
    ff_thread_report_progress(&sl->h264->cur_pic_ptr->tf, (int)last, bottom);
    return true;
}

bool vds_er_enabled(uint64_t job, uint64_t *enabled)
{
    *enabled = CONFIG_ERROR_RESILIENCE && vds_slice(job)->h264->enable_er;
    return true;
}

bool vds_er(uint64_t job, uint64_t x, uint64_t y, uint64_t error)
{
#if CONFIG_ERROR_RESILIENCE
    H264SliceContext *sl = vds_slice(job);
    ff_er_add_slice(sl->er, sl->resync_mb_x, sl->resync_mb_y, (int)x, (int)y,
                    error ? ER_MB_ERROR : ER_MB_END);
#endif
    return true;
}

bool vds_log(uint64_t job, uint64_t kind, uint64_t value)
{
    H264SliceContext *sl = vds_slice(job);
    const H264Context *h = sl->h264;
    switch (kind) {
    case 0: av_log(h->avctx, AV_LOG_ERROR, "Slice overlaps with next at %d\n", (int)value); break;
    case 1: av_log(h->avctx, AV_LOG_DEBUG, "bytestream overread %td\n", (ptrdiff_t)value); break;
    case 2: av_log(h->avctx, AV_LOG_ERROR, "error while decoding MB %d %d, bytestream %td\n",
                   sl->mb_x, sl->mb_y, (ptrdiff_t)value); break;
    case 3: av_log(h->avctx, AV_LOG_ERROR, "error while decoding MB %d %d\n", sl->mb_x, sl->mb_y); break;
    case 4: ff_tlog(h->avctx, "slice end %d %d\n", get_bits_count(&sl->gb), sl->gb.size_in_bits); break;
    }
    return true;
}

bool vds_restore(uint64_t job, uint64_t filter)
{
    vds_slice(job)->deblocking_filter = filter;
    return true;
}

static int ff_vive_avc_decode_slice(AVCodecContext *avctx, void *arg)
{
    uint64_t result;
    return vive_avc_decode_slice((uintptr_t)arg, &result) ? (int)result : AVERROR_INVALIDDATA;
}
#endif
