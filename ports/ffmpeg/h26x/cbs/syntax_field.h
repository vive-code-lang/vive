/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CBS_SYNTAX_FIELD_H
#define VIVE_H26X_CBS_SYNTAX_FIELD_H
#include <stdbool.h>
#include "libavcodec/cbs_h2645.h"
#include "libavcodec/cbs_internal.h"

typedef struct FFViveCBSSyntax {
    CodedBitstreamContext *ctx;
    GetBitContext *gb;
    PutBitContext *pb;
    int error;
} FFViveCBSSyntax;

static inline FFViveCBSSyntax ffv_cbs_read_cursor(CodedBitstreamContext *ctx, GetBitContext *gb)
{
    return (FFViveCBSSyntax){ .ctx = ctx, .gb = gb };
}

static inline FFViveCBSSyntax ffv_cbs_write_cursor(CodedBitstreamContext *ctx, PutBitContext *pb)
{
    return (FFViveCBSSyntax){ .ctx = ctx, .pb = pb };
}

#define FFV_CBS_CURSOR(ctx, rw) _Generic((rw), GetBitContext *: ffv_cbs_read_cursor, \
                                              PutBitContext *: ffv_cbs_write_cursor)((ctx), (rw))

enum FFViveCBSFieldEncoding {
    FFV_CBS_SIMPLE, FFV_CBS_U, FFV_CBS_I, FFV_CBS_UE, FFV_CBS_SE, FFV_CBS_INFER
};

/* Surface selects the encoding, width, range and syntax order. Typed
 * adapters provide the field's native value and its original trace label. */
static inline bool ffv_cbs_syntax_field(FFViveCBSSyntax *s, int encoding,
                                        int width, const char *name, const int *subs,
                                        int64_t low, int64_t high, int64_t *value)
{
    if (encoding == FFV_CBS_INFER) {
        if (s->gb)
            *value = low;
        else if (*value != low) {
            av_log(s->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: "
                   "%"PRId64", but should be %"PRId64".\n", name, *value, low);
            s->error = AVERROR_INVALIDDATA;
            return false;
        }
        return true;
    }
    if (s->gb) {
        uint32_t u;
        int32_t i;
        switch (encoding) {
        case FFV_CBS_SIMPLE:
            s->error = ff_cbs_read_simple_unsigned(s->ctx, s->gb, width, name, &u);
            break;
        case FFV_CBS_U:
            s->error = ff_cbs_read_unsigned(s->ctx, s->gb, width, name, subs, &u, low, high);
            break;
        case FFV_CBS_I:
            s->error = ff_cbs_read_signed(s->ctx, s->gb, width, name, subs, &i, low, high);
            break;
        case FFV_CBS_UE:
            s->error = ff_cbs_read_ue_golomb(s->ctx, s->gb, name, subs, &u, low, high);
            break;
        case FFV_CBS_SE:
            s->error = ff_cbs_read_se_golomb(s->ctx, s->gb, name, subs, &i, low, high);
            break;
        default:
            av_unreachable("unknown syntax field encoding");
        }
        if (s->error >= 0)
            *value = encoding == FFV_CBS_I || encoding == FFV_CBS_SE ? (int64_t)i : (int64_t)u;
    } else {
        switch (encoding) {
        case FFV_CBS_SIMPLE:
            s->error = ff_cbs_write_simple_unsigned(s->ctx, s->pb, width, name, *value);
            break;
        case FFV_CBS_U:
            s->error = ff_cbs_write_unsigned(s->ctx, s->pb, width, name, subs, *value, low, high);
            break;
        case FFV_CBS_I:
            s->error = ff_cbs_write_signed(s->ctx, s->pb, width, name, subs, *value, low, high);
            break;
        case FFV_CBS_UE:
            s->error = ff_cbs_write_ue_golomb(s->ctx, s->pb, name, subs, *value, low, high);
            break;
        case FFV_CBS_SE:
            s->error = ff_cbs_write_se_golomb(s->ctx, s->pb, name, subs, *value, low, high);
            break;
        default:
            av_unreachable("unknown syntax field encoding");
        }
    }
    return s->error >= 0;
}

#endif
