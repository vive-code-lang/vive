/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_REF_WEIGHTS_LOCAL
#include VIVE_REF_WEIGHTS_LOCAL
#else
#include "vive_ref_weights.h"
#endif

typedef struct AVCReferences {
    GetBitContext *bits;
    H264PredWeightTable *table;
    void *logctx;
} AVCReferences;

static AVCReferences *avcrefs(uint64_t h) { return (AVCReferences *)(uintptr_t)h; }

bool ff_vive_ref_bit(uint64_t h, uint64_t *value)
{
    *value = get_bits1(avcrefs(h)->bits);
    return true;
}

bool ff_vive_ref_ue(uint64_t h, uint64_t *value)
{
    *value = (uint32_t)get_ue_golomb(avcrefs(h)->bits);
    return true;
}

bool ff_vive_ref_ue31(uint64_t h, uint64_t *value)
{
    *value = get_ue_golomb_31(avcrefs(h)->bits);
    return true;
}

bool ff_vive_ref_se(uint64_t h, uint64_t *value)
{
    *value = (uint32_t)get_se_golomb(avcrefs(h)->bits);
    return true;
}

bool ff_vive_ref_overflow(uint64_t h, uint64_t ignored, uint64_t a, uint64_t b, uint64_t max)
{
    void *ctx = avcrefs(h)->logctx;
    if (ignored)
        av_log(ctx, AV_LOG_DEBUG, "reference overflow %u > %u \n", (unsigned)b, (unsigned)max);
    else
        av_log(ctx, AV_LOG_ERROR, "reference overflow %u > %u or %u > %u\n",
               (unsigned)a, (unsigned)max, (unsigned)b, (unsigned)max);
    return true;
}

bool ff_vive_weight_denominator(uint64_t h, uint64_t plane, uint64_t value)
{
    H264PredWeightTable *t = avcrefs(h)->table;
    if (plane)
        t->chroma_log2_weight_denom = value;
    else
        t->luma_log2_weight_denom = value;
    return true;
}

bool ff_vive_weight_bad_denom(uint64_t h, uint64_t plane, uint64_t value)
{
    av_log(avcrefs(h)->logctx, AV_LOG_ERROR, "%s_log2_weight_denom %d is out of range\n",
           plane ? "chroma" : "luma", (int)value);
    return true;
}

bool ff_vive_weight_clear_flags(uint64_t h, uint64_t list)
{
    H264PredWeightTable *t = avcrefs(h)->table;
    t->luma_weight_flag[list] = t->chroma_weight_flag[list] = 0;
    return true;
}

bool ff_vive_weight_flag(uint64_t h, uint64_t list, uint64_t plane)
{
    H264PredWeightTable *t = avcrefs(h)->table;
    (plane ? t->chroma_weight_flag : t->luma_weight_flag)[list] = 1;
    return true;
}

bool ff_vive_weight_finish(uint64_t h, uint64_t use, uint64_t color)
{
    H264PredWeightTable *t = avcrefs(h)->table;
    t->use_weight = use;
    t->use_weight_chroma = color;
    return true;
}

static int avc_ref_counts(int *lists, int refs[2], GetBitContext *gb, const PPS *pps,
                          int kind, int structure, void *logctx)
{
    AVCReferences r = { .bits = gb, .logctx = logctx };
    uint64_t n = 0, a = 0, b = 0;
    bool ok = vive_avc_ref_counts((uintptr_t)&r, kind, structure == PICT_FRAME,
                                  pps->ref_count[0], pps->ref_count[1], &n, &a, &b);
    *lists = n;
    refs[0] = a;
    refs[1] = b;
    return ok ? 0 : AVERROR_INVALIDDATA;
}

int ff_h264_pred_weight_table(GetBitContext *gb, const SPS *sps, const int *refs,
                              int kind, H264PredWeightTable *t, int structure, void *logctx)
{
    AVCReferences r = { .bits = gb, .logctx = logctx, .table = t };
    if (vive_avc_ref_weights((uintptr_t)&r, (uint8_t *)t->luma_weight, sizeof(t->luma_weight),
                             (uint8_t *)t->chroma_weight, sizeof(t->chroma_weight), refs[0],
                             refs[1], kind, structure == PICT_FRAME, sps->chroma_format_idc,
                             HAVE_BIGENDIAN))
        return 0;
    avpriv_request_sample(logctx, "Out of range weight");
    return AVERROR_INVALIDDATA;
}
