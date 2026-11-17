/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_mmco_api.h"

typedef struct AVCMarkReader {
    H264ParseContext *parser;
    GetBitContext *bits;
    void *logctx;
    int kind;
    int refs[2];
} AVCMarkReader;

static AVCMarkReader *mark_reader(uint64_t h) { return (AVCMarkReader *)(uintptr_t)h; }

bool ff_vive_avc_mmco_bit(uint64_t h, uint64_t *value)
{
    *value = get_bits1(mark_reader(h)->bits);
    return true;
}

bool ff_vive_avc_mmco_ue31(uint64_t h, uint64_t *value)
{
    *value = get_ue_golomb_31(mark_reader(h)->bits);
    return true;
}

bool ff_vive_avc_mmco_skip_ue(uint64_t h)
{
    get_ue_golomb(mark_reader(h)->bits);
    return true;
}

bool ff_vive_avc_mmco_skip_long_ue(uint64_t h)
{
    get_ue_golomb_long(mark_reader(h)->bits);
    return true;
}

bool ff_vive_avc_mmco_bits_remain(uint64_t h)
{
    return get_bits_left(mark_reader(h)->bits) > 0;
}

bool ff_vive_avc_mmco_ref_counts(uint64_t h, uint64_t *lists, uint64_t *l0, uint64_t *l1)
{
    AVCMarkReader *r = mark_reader(h);
    H264ParseContext *p = r->parser;
    int n;
    if (ff_h264_parse_ref_count(&n, r->refs, r->bits, p->ps.pps, r->kind,
                                p->picture_structure, r->logctx) < 0)
        return false;
    *lists = n;
    *l0 = r->refs[0];
    *l1 = r->refs[1];
    return true;
}

bool ff_vive_avc_mmco_weights(uint64_t h)
{
    AVCMarkReader *r = mark_reader(h);
    H264PredWeightTable weights;
    ff_h264_pred_weight_table(r->bits, r->parser->ps.sps, r->refs, r->kind, &weights,
                              r->parser->picture_structure, r->logctx);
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
    uint64_t reset;
    return vive_avc_mmco_reset((uintptr_t)&r, r.kind, pps->redundant_pic_cnt_present,
                               pps->weighted_pred, pps->weighted_bipred_idc,
                               H264_MAX_MMCO_COUNT, &reset) ? (int)reset : AVERROR_INVALIDDATA;
}
