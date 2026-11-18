/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_J2K_TIER1_LOCAL
#include VIVE_J2K_TIER1_LOCAL
#else
#include "j2k_tier1.h"
#endif

#ifdef J2K_TIER1_DECODER

bool ff_vive_j2k_read_bit(uint64_t handle, uint64_t cx, uint64_t *out)
{
    MqcState *mq = (MqcState *)(uintptr_t)handle;
    *out = ff_mqc_decode(mq, mq->cx_states + cx);
    return true;
}

bool ff_vive_j2k_open_segment(uint64_t handle, uint64_t addr, uint64_t raw, uint64_t reset)
{
    ff_mqc_initdec((MqcState *)(uintptr_t)handle, (uint8_t *)(uintptr_t)addr, raw, reset);
    return true;
}

bool ff_vive_j2k_reset_contexts(uint64_t handle)
{
    ff_mqc_init_contexts((MqcState *)(uintptr_t)handle);
    return true;
}

bool ff_vive_j2k_cursor(uint64_t handle, uint64_t *out)
{
    *out = (uintptr_t)((MqcState *)(uintptr_t)handle)->bp;
    return true;
}

bool ff_vive_j2k_report(uint64_t log, uint64_t kind, uint64_t value, uint64_t pass, uint64_t count)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)log;
    switch (kind) {
    case 0: av_log(avctx, AV_LOG_ERROR, "Segmentation symbol value incorrect\n"); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "bpno (%d) became invalid\n", (int)value); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "Missing needed termination \n"); break;
    case 3: av_log(avctx, AV_LOG_WARNING, "Mid mismatch %td in pass %d of %d\n",
                   (ptrdiff_t)value, (int)pass, (int)count); break;
    case 4: av_log(avctx, AV_LOG_WARNING, "End mismatch %td\n", (ptrdiff_t)value); break;
    case 5: av_log(avctx, AV_LOG_WARNING, "Synthetic End of Stream Marker Read.\n"); break;
    }
    return true;
}

static int decode_cblk(const Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *codsty,
                       Jpeg2000T1Context *t1, Jpeg2000Cblk *cblk, int width, int height,
                       int bandpos, uint8_t roi_shift, int mb)
{
    uint64_t result;
    av_assert0(width <= 1024U && height <= 1024U && width * height <= 4096);
    if (!vive_j2k_decode_block((uint8_t *)t1->data, sizeof(t1->data),
                               (uint8_t *)t1->flags, sizeof(t1->flags),
                               (uint8_t *)cblk->data_start, cblk->data_start ?
                                   ((size_t)cblk->nb_terminations + 1) * sizeof(*cblk->data_start) : 0,
                               (uintptr_t)&t1->mqc, (uintptr_t)s->avctx, (uintptr_t)cblk->data,
                               cblk->length, t1->stride, width, height, bandpos, codsty->cblk_style,
                               cblk->npasses, cblk->nonzerobits, roi_shift, mb, cblk->nb_terminations,
                               (uint32_t)AVERROR_INVALIDDATA, HAVE_BIGENDIAN, &result))
        return AVERROR_INVALIDDATA;
    return (int32_t)result;
}

static void j2k_dequantize(int x, int y, Jpeg2000Cblk *cblk, Jpeg2000Component *comp,
                           Jpeg2000T1Context *t1, Jpeg2000Band *band, int mb, int type)
{
    int width = cblk->coord[0][1] - cblk->coord[0][0];
    int height = cblk->coord[1][1] - cblk->coord[1][0];
    int pitch = comp->coord[0][1] - comp->coord[0][0];
    int rows = comp->coord[1][1] - comp->coord[1][0];
    uint8_t *dst = type == FF_DWT97 ? (uint8_t *)comp->f_data : (uint8_t *)comp->i_data;
    uint64_t factor = type == FF_DWT53 ? (uint32_t)band->i_stepsize : av_float2int(band->f_stepsize);
    uint64_t result;
    av_assert0(vive_j2k_dequant((uint8_t *)t1->data, sizeof(t1->data), dst, 4 * (size_t)pitch * rows,
                                width, height, t1->stride, pitch, x, y, mb, type, factor,
                                HAVE_BIGENDIAN, &result));
    if (type == FF_DWT97_INT)
        band->i_stepsize = (int32_t)result;
}

#define DEQUANTIZE(name, type) \
static void name(int x, int y, Jpeg2000Cblk *cblk, Jpeg2000Component *comp, \
                 Jpeg2000T1Context *t1, Jpeg2000Band *band, int mb) \
{ \
    j2k_dequantize(x, y, cblk, comp, t1, band, mb, type); \
}
DEQUANTIZE(dequantization_float, FF_DWT97)
DEQUANTIZE(dequantization_int, FF_DWT53)
DEQUANTIZE(dequantization_int_97, FF_DWT97_INT)
#undef DEQUANTIZE

#else
#include "mq_adapter.h"
#endif
