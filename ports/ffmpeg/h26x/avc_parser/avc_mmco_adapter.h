/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_mmco_api.h"
#include "bit_context.h"

typedef struct AVCMarkReader {
    H264ParseContext *parser;
    GetBitContext *bits;
    void *logctx;
    int kind;
    int refs[2];
} AVCMarkReader;

static AVCMarkReader *mark_reader(uint64_t h) { return (AVCMarkReader *)(uintptr_t)h; }

bool ff_vive_avc_mmco_ref_counts(uint64_t h, uint64_t pos, uint64_t *next, uint64_t *valid,
                                 uint64_t *lists, uint64_t *l0, uint64_t *l1)
{
    AVCMarkReader *r = mark_reader(h);
    H264ParseContext *p = r->parser;
    int n = 0;
    ff_vive_h26x_at(r->bits, pos);
    *valid = ff_h264_parse_ref_count(&n, r->refs, r->bits, p->ps.pps, r->kind,
                                     p->picture_structure, r->logctx) >= 0;
    *next = get_bits_count(r->bits);
    *lists = n;
    *l0 = r->refs[0];
    *l1 = r->refs[1];
    return true;
}

bool ff_vive_avc_mmco_weights(uint64_t h, uint64_t pos, uint64_t *next)
{
    AVCMarkReader *r = mark_reader(h);
    H264PredWeightTable weights;
    ff_vive_h26x_at(r->bits, pos);
    ff_h264_pred_weight_table(r->bits, r->parser->ps.sps, r->refs, r->kind, &weights,
                              r->parser->picture_structure, r->logctx);
    *next = get_bits_count(r->bits);
    return true;
}

bool ff_vive_avc_mmco_report(uint64_t h, uint64_t cause, uint64_t value)
{
    static const char *const messages[] = {
        "illegal reordering_of_pic_nums_idc %d\n",
        "reference count %d overflow\n",
        "illegal memory management control operation %d\n",
    };
    av_log(mark_reader(h)->logctx, AV_LOG_ERROR, messages[cause], (int)value);
    return true;
}

static int scan_mmco_reset(AVCodecParserContext *s, GetBitContext *gb, void *logctx)
{
    H264ParseContext *p = s->priv_data;
    AVCMarkReader r = { .parser = p, .bits = gb, .logctx = logctx, .kind = s->pict_type & 3 };
    const PPS *pps = p->ps.pps;
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t next, reset;
    if (!vive_avc_mmco_reset(bits.data, bits.bytes, (uintptr_t)&r, bits.pos, bits.end,
                             bits.limit, r.kind, pps->redundant_pic_cnt_present,
                             pps->weighted_pred, pps->weighted_bipred_idc, H264_MAX_MMCO_COUNT,
                             &next, &reset))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    return reset > 1 ? AVERROR_INVALIDDATA : (int)reset;
}
