/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_dct_scan.h"
#include "jdct_vive.h"

typedef struct {
    MJpegDecodeContext *s;
    GetBitContext mask;
} ViveMJPEGScan;

int ff_mjpeg_restart_step(MJpegDecodeContext *s)
{
    uint64_t next, changed;
    av_assert0(vive_mjpeg_dct_restart_tick(s->restart_interval, (int64_t)s->restart_count,
                                          &next, &changed));
    s->restart_count = (int)next;
    return (int)changed;
}

static MJpegDecodeContext *mjpeg_scan_context(uint64_t job)
{
    return ((ViveMJPEGScan *)(uintptr_t)job)->s;
}

static void shift_output(MJpegDecodeContext *s, uint8_t *ptr, int linesize)
{
    unsigned size = 8 >> s->avctx->lowres;
    size_t step = FFABS((int64_t)linesize);
    size_t n = (size - 1) * step + size * (1 + (s->bits > 8));
    if (linesize < 0)
        ptr += (ptrdiff_t)(size - 1) * linesize;
    av_assert0(vive_mjpeg_dct_shift_block(ptr, n, size, step, linesize < 0,
                                         s->bits, HAVE_BIGENDIAN));
}

bool ff_vive_mjpeg_mask_init(uint64_t job, uint64_t bits)
{
    ViveMJPEGScan *scan = (void *)(uintptr_t)job;
    init_get_bits(&scan->mask, scan->s->mb_bitmask, bits);
    return true;
}

bool ff_vive_mjpeg_mask_bit(uint64_t job, uint64_t *bit)
{
    *bit = get_bits1(&((ViveMJPEGScan *)(uintptr_t)job)->mask);
    return true;
}

bool ff_vive_mjpeg_mark_dc(uint64_t job, uint64_t plane)
{
    mjpeg_scan_context(job)->coefs_finished[plane] |= 1;
    return true;
}

bool ff_vive_mjpeg_start_field(uint64_t job, uint64_t *bottom)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    s->restart_count = -1;
    *bottom = s->bottom_field;
    return true;
}

bool ff_vive_mjpeg_advance_restart(uint64_t job, uint64_t *changed)
{
    *changed = ff_mjpeg_should_restart(mjpeg_scan_context(job));
    return true;
}

bool ff_vive_mjpeg_unescape(uint64_t job, uint64_t *code)
{
    *code = (int64_t)ff_mjpeg_unescape_sos(mjpeg_scan_context(job));
    return true;
}

bool ff_vive_mjpeg_align(uint64_t job)
{
    align_get_bits(&mjpeg_scan_context(job)->gb);
    return true;
}

bool ff_vive_mjpeg_reset_dc(uint64_t job, uint64_t component, uint64_t value)
{
    mjpeg_scan_context(job)->last_dc[component] = value;
    return true;
}

bool ff_vive_mjpeg_remaining(uint64_t job, uint64_t *bits)
{
    *bits = (int64_t)get_bits_left(&mjpeg_scan_context(job)->gb);
    return true;
}

bool ff_vive_mjpeg_copy(uint64_t job, uint64_t plane, uint64_t offset)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    unsigned size = 8 >> s->avctx->lowres;
    int line = s->linesize[plane];
    size_t step = FFABS((int64_t)line), bytes = (size - 1) * step + size;
    ptrdiff_t start = (int64_t)offset + (line < 0 ? (ptrdiff_t)(size - 1) * line : 0);
    return vive_mjpeg_dct_reference_block(s->reference->data[plane] + start, bytes,
                                          s->picture_ptr->data[plane] + start, bytes,
                                          size, step, line < 0);
}

bool ff_vive_mjpeg_block(uint64_t job, uint64_t i, uint64_t *code)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    s->bdsp.clear_block(s->block);
    *code = (int64_t)decode_block(s, s->block, i, s->dc_index[i], s->ac_index[i],
                                  s->quant_matrixes[s->quant_sindex[i]]);
    return true;
}

bool ff_vive_mjpeg_put_block(uint64_t job, uint64_t plane, uint64_t offset)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    s->idsp.idct_put(s->picture_ptr->data[plane] + (int64_t)offset, s->linesize[plane], s->block);
    return true;
}

bool ff_vive_mjpeg_shift_at(uint64_t job, uint64_t plane, uint64_t offset)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    shift_output(s, s->picture_ptr->data[plane] + (int64_t)offset, s->linesize[plane]);
    return true;
}

bool ff_vive_mjpeg_dc(uint64_t job, uint64_t i, uint64_t plane, uint64_t index,
                      uint64_t low, uint64_t *code)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    *code = (int64_t)decode_dc_progressive(s, s->blocks[plane][index], i, s->dc_index[i],
                                            s->quant_matrixes[s->quant_sindex[i]], low);
    return true;
}

bool ff_vive_mjpeg_refine_dc(uint64_t job, uint64_t i, uint64_t plane, uint64_t index, uint64_t low)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    int16_t *block = s->blocks[plane][index];
    uint64_t refined;
    if (!vive_mjpeg_dct_refine_dc((uint16_t)block[0], s->quant_matrixes[s->quant_sindex[i]][0],
                                  low, get_bits1(&s->gb), &refined))
        return false;
    block[0] = (int16_t)refined;
    return true;
}

bool ff_vive_mjpeg_bad_block(uint64_t job, uint64_t y, uint64_t x)
{
    av_log(mjpeg_scan_context(job)->avctx, AV_LOG_ERROR, "error y=%d x=%d\n", (int)y, (int)x);
    return true;
}

bool ff_vive_mjpeg_bad_mask(uint64_t job)
{
    av_log(mjpeg_scan_context(job)->avctx, AV_LOG_ERROR, "mb_bitmask_size mismatches\n");
    return true;
}

bool ff_vive_mjpeg_overread(uint64_t job, uint64_t amount)
{
    av_log(mjpeg_scan_context(job)->avctx, AV_LOG_ERROR, "overread %d\n", (int)amount);
    return true;
}

bool ff_vive_mjpeg_trace_block(uint64_t job, uint64_t y, uint64_t x, uint64_t dy, uint64_t dx,
                               uint64_t plane, uint64_t bottom, uint64_t by, uint64_t bx)
{
    AVCodecContext *ctx = mjpeg_scan_context(job)->avctx;
    ff_dlog(ctx, "mb: %d %d processed\n", (int)y, (int)x);
    ff_dlog(ctx, "%d %d %d %d %d %d %d %d \n", (int)x, (int)y, (int)dx, (int)dy,
            (int)plane, (int)bottom, (int)(by * 8), (int)(bx * 8));
    return true;
}

bool ff_vive_mjpeg_cursor(uint64_t job, uint64_t *available, uint64_t *used)
{
    GetByteContext *bytes = &mjpeg_scan_context(job)->gB;
    *available = bytestream2_get_bytes_left(bytes);
    *used = bytestream2_tell(bytes);
    return true;
}

bool ff_vive_mjpeg_previous(uint64_t job, uint64_t *marker)
{
    *marker = AV_RB16(mjpeg_scan_context(job)->gB.buffer - 2);
    return true;
}

bool ff_vive_mjpeg_flip(uint64_t job)
{
    MJpegDecodeContext *s = mjpeg_scan_context(job);
    av_log(s->avctx, AV_LOG_DEBUG, "AVRn interlaced picture marker found\n");
    s->bottom_field ^= 1;
    return true;
}

static int mjpeg_decode_scan(MJpegDecodeContext *s)
{
    ViveMJPEGScan scan = { .s = s };
    uint8_t descriptors[MAX_COMPONENTS * 16];
    int hshift, vshift;
    bool has_mask = s->avctx->codec_id == AV_CODEC_ID_MXPEG && s->mb_bitmask;
    av_pix_fmt_get_chroma_sub_sample(s->avctx->pix_fmt, &hshift, &vshift);
    for (int i = 0; i < s->nb_components_sos; i++) {
        uint8_t *d = descriptors + i * 16;
        int plane = s->comp_index[i];
        d[0] = plane;
        d[1] = s->h_scount[i];
        d[2] = s->v_scount[i];
        d[3] = s->nb_blocks[i];
        AV_WL64(d + 4, (uint64_t)(int64_t)s->linesize[plane]);
        AV_WL32(d + 12, s->block_stride[plane]);
    }
#ifdef DEBUG
    const int trace = 1;
#else
    const int trace = 0;
#endif
    uint64_t status;
    if (!vive_mjpeg_dct_scan(descriptors, s->nb_components_sos * 16, (uintptr_t)&scan,
                             s->nb_components_sos, s->mb_width, s->mb_height, s->width, s->height,
                             hshift, vshift, s->avctx->lowres, s->bits, s->progressive, s->Ah, s->Al,
                             s->interlaced, s->avctx->codec_id == AV_CODEC_ID_THP,
                             has_mask, s->mb_bitmask_size, trace, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
