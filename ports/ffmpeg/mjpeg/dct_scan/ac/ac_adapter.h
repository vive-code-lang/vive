/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ac_vive.h"

bool ff_vive_jscan_start_band(uint64_t job, uint64_t mask)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    s->coefs_finished[s->comp_index[0]] = mask;
    s->restart_count = -1;
    return true;
}

bool ff_vive_jscan_restart_ac(uint64_t job, uint64_t *status, uint64_t *restarted)
{
    int restart = 0;
    *status = (int64_t)ff_mjpeg_handle_restart((MJpegDecodeContext *)(uintptr_t)job, &restart);
    *restarted = restart;
    return true;
}

typedef int ViveProgressiveBlock(MJpegDecodeContext *, int16_t *, uint8_t *,
                                 int, uint16_t *, int, int, int, int *);

static bool jscan_block(uint64_t job, uint64_t index, uint64_t pending,
                        uint64_t *status, uint64_t *next, uint64_t *left,
                        ViveProgressiveBlock *decode)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    int c = s->comp_index[0], eob = pending;
    *status = (int64_t)decode(s, s->blocks[c][index], &s->last_nnz[c][index], s->ac_index[0],
                              s->quant_matrixes[s->quant_sindex[0]], s->Ss, s->Se, s->Al, &eob);
    *left = (int64_t)get_bits_left(&s->gb);
    *next = eob;
    return true;
}

bool ff_vive_jscan_first_block(uint64_t job, uint64_t index, uint64_t pending,
                               uint64_t *status, uint64_t *next, uint64_t *left)
{
    return jscan_block(job, index, pending, status, next, left, decode_block_progressive);
}

bool ff_vive_jscan_refine_block(uint64_t job, uint64_t index, uint64_t pending,
                                uint64_t *status, uint64_t *next, uint64_t *left)
{
    return jscan_block(job, index, pending, status, next, left, decode_block_refinement);
}

bool ff_vive_jscan_invalid_band(uint64_t job, uint64_t first, uint64_t last)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    av_log(s->avctx, AV_LOG_ERROR, "SS/SE %d/%d is invalid\n", (int)first, (int)last);
    return true;
}

bool ff_vive_jscan_invalid_block(uint64_t job, uint64_t x, uint64_t y)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    av_log(s->avctx, AV_LOG_ERROR, "error y=%d x=%d\n", (int)y, (int)x);
    return true;
}

bool ff_vive_jscan_plane(uint64_t job, uint64_t c, uint64_t *h, uint64_t *v,
                         uint64_t *stride, uint64_t *linesize, uint64_t *mask)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    *h = s->h_count[c];
    *v = s->v_count[c];
    *stride = s->block_stride[c];
    *linesize = (int64_t)s->linesize[c];
    *mask = s->coefs_finished[c];
    return true;
}

bool ff_vive_jscan_incomplete(uint64_t job, uint64_t c)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    av_log(s->avctx, AV_LOG_WARNING, "component %d is incomplete\n", (int)c);
    return true;
}

bool ff_vive_jscan_put(uint64_t job, uint64_t c, uint64_t index, uint64_t offset)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    uint8_t *dst = s->picture_ptr->data[c] + (ptrdiff_t)(int64_t)offset;
    s->idsp.idct_put(dst, s->linesize[c], s->blocks[c][index]);
    return true;
}

bool ff_vive_jscan_shift(uint64_t job, uint64_t c, uint64_t offset)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    shift_output(s, s->picture_ptr->data[c] + (ptrdiff_t)(int64_t)offset, s->linesize[c]);
    return true;
}

static int mjpeg_decode_scan_progressive_ac(MJpegDecodeContext *s)
{
    uint64_t rc;
    int c = s->comp_index[0];
    av_assert0(s->Ss >= 0 && s->Ah >= 0 && s->Al >= 0);
    return vive_mjpeg_scan_progressive_ac((uintptr_t)s, s->mb_width, s->mb_height,
                                          s->block_stride[c], s->Ss, s->Se, s->Ah,
                                          s->coefs_finished[c], &rc) ? (int32_t)rc : AVERROR_INVALIDDATA;
}

static void mjpeg_idct_scan_progressive_ac(MJpegDecodeContext *s)
{
    vive_mjpeg_scan_progressive_idct((uintptr_t)s, s->nb_components, s->width, s->height,
                                     s->bits, s->h_max, s->v_max, s->lossless,
                                     s->avctx->lowres, s->interlaced && s->bottom_field);
}
