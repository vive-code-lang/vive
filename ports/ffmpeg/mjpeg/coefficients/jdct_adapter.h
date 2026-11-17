/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jdct_vive.h"

typedef struct ViveMJPEGCoefficients {
    MJpegDecodeContext *s;
    GetBitContext bits;
    unsigned cache;
    int component, dc, ac;
} ViveMJPEGCoefficients;

/* GET_VLC leaves the unread suffix in its cache. Keep it even if its cursor
 * reaches FFmpeg's eight-bit padding limit before the symbol is exhausted. */
bool ff_vive_jdct_symbol(uint64_t job, uint64_t table, uint64_t *raw)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    const VLCElem *vlc = r->s->vlcs[table][table ? r->ac : r->dc].table;
    int code;
    OPEN_READER(re, &r->bits);
    UPDATE_CACHE(re, &r->bits);
    GET_VLC(code, re, &r->bits, vlc, 9, 2);
    r->cache = GET_CACHE(re, &r->bits);
    CLOSE_READER(re, &r->bits);
    *raw = (uint32_t)code;
    return true;
}

bool ff_vive_jdct_bits(uint64_t job, uint64_t width, uint64_t *bits)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    *bits = get_bits(&r->bits, width);
    return true;
}

bool ff_vive_jdct_tail(uint64_t job, uint64_t width, uint64_t *bits)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    *bits = r->cache >> (32 - width);
    skip_bits_long(&r->bits, width);
    return true;
}

bool ff_vive_jdct_publish(uint64_t job)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    r->s->gb = r->bits;
    return true;
}

bool ff_vive_jdct_set_predictor(uint64_t job, uint64_t value)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    r->s->last_dc[r->component] = (int32_t)value;
    return true;
}

bool ff_vive_jdct_report(uint64_t job, uint64_t kind, uint64_t index)
{
    ViveMJPEGCoefficients *r = (void *)(uintptr_t)job;
    if (kind == 0)
        av_log(r->s->avctx, AV_LOG_ERROR, "mjpeg_decode_dc: bad vlc: %d\n", r->dc);
    else
        av_log(r->s->avctx, AV_LOG_ERROR, kind == 1 ? "error count: %d\n" : "ZRL overflow: %d\n",
               (int)index);
    return true;
}

static inline int mjpeg_decode_dc(MJpegDecodeContext *s, int dc_index, int *val)
{
    ViveMJPEGCoefficients r = { .s = s, .bits = s->gb, .dc = dc_index };
    uint64_t delta;
    if (!vive_mjpeg_dct_dc((uintptr_t)&r, &delta))
        return AVERROR_INVALIDDATA;
    *val = (int32_t)delta;
    return 0;
}

static int decode_block(MJpegDecodeContext *s, int16_t *block, int component,
                        int dc_index, int ac_index, uint16_t *quant)
{
    ViveMJPEGCoefficients r = { .s = s, .bits = s->gb, .dc = dc_index, .ac = ac_index,
                                .component = component };
    return vive_mjpeg_dct_sequential((uintptr_t)&r, (uint8_t *)block, 64 * sizeof(*block),
                                     s->permutated_scantable, sizeof(s->permutated_scantable),
                                     (const uint8_t *)quant, 64 * sizeof(*quant), HAVE_BIGENDIAN,
                                     s->last_dc[component]) ? 0 : AVERROR_INVALIDDATA;
}

static int decode_dc_progressive(MJpegDecodeContext *s, int16_t *block, int component,
                                 int dc_index, uint16_t *quant, int Al)
{
    ViveMJPEGCoefficients r = { .s = s, .bits = s->gb, .dc = dc_index, .component = component };
    return vive_mjpeg_dct_initial_dc((uintptr_t)&r, (uint8_t *)block, 64 * sizeof(*block),
                                     (const uint8_t *)quant, 64 * sizeof(*quant), HAVE_BIGENDIAN,
                                     s->last_dc[component], Al) ? 0 : AVERROR_INVALIDDATA;
}

static int jdct_decode_ac(MJpegDecodeContext *s, int16_t *block, uint8_t *last_nnz,
                          int ac_index, uint16_t *quant, int Ss, int Se, int Al, int *eob,
                          ViveMJPEGAC *decode, int error)
{
    ViveMJPEGCoefficients r = { .s = s, .bits = s->gb, .ac = ac_index };
    uint64_t last, next;
    if (!decode((uintptr_t)&r, (uint8_t *)block, 64 * sizeof(*block),
                s->permutated_scantable, sizeof(s->permutated_scantable),
                (const uint8_t *)quant, 64 * sizeof(*quant), HAVE_BIGENDIAN,
                Ss, Se, Al, *last_nnz, *eob, &last, &next))
        return error;
    *last_nnz = last;
    *eob = next;
    return 0;
}

static int decode_block_progressive(MJpegDecodeContext *s, int16_t *block, uint8_t *last_nnz,
                                    int ac_index, uint16_t *quant, int Ss, int Se, int Al, int *eob)
{
    return jdct_decode_ac(s, block, last_nnz, ac_index, quant, Ss, Se, Al, eob,
                          vive_mjpeg_dct_first_ac, AVERROR_INVALIDDATA);
}

static int decode_block_refinement(MJpegDecodeContext *s, int16_t *block, uint8_t *last_nnz,
                                   int ac_index, uint16_t *quant, int Ss, int Se, int Al, int *eob)
{
    return jdct_decode_ac(s, block, last_nnz, ac_index, quant, Ss, Se, Al, eob,
                          vive_mjpeg_dct_refine_ac, -1);
}
