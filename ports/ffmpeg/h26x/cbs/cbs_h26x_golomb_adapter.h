/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_h26x_cbs.h>

bool ff_vive_cbs_peek(uint64_t reader, uint64_t width, uint64_t *field)
{
    *field = show_bits_long((GetBitContext *)(uintptr_t)reader, width);
    return true;
}

bool ff_vive_cbs_suffix(uint64_t reader, uint64_t skip, uint64_t width, uint64_t *field)
{
    GetBitContext gb = *(GetBitContext *)(uintptr_t)reader;
    skip_bits_long(&gb, skip);
    *field = get_bits_long(&gb, width);
    return true;
}

static void vive_cbs_range(CodedBitstreamContext *ctx, const char *name, int sign,
                           uint32_t value, uint32_t minimum, uint32_t maximum)
{
    if (sign)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRId32", but must be in [%"PRId32",%"PRId32"].\n",
               name, (int32_t)value, (int32_t)minimum, (int32_t)maximum);
    else
        av_log(ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRIu32", but must be in [%"PRIu32",%"PRIu32"].\n",
               name, value, minimum, maximum);
}

static int vive_cbs_read(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name,
                         const int *subscripts, void *out, int sign, uint32_t minimum, uint32_t maximum)
{
    int left = get_bits_left(gbc), width = av_clip(left, 0, 32);
    uint32_t head = width ? show_bits_long(gbc, width) : 0;
    uint64_t used, field, outcome;
    CBS_TRACE_READ_START();
    if (!vive_cbs_read_golomb((uintptr_t)gbc, FFMAX(left, 0), head, sign, minimum, maximum,
                              &used, &field, &outcome))
        return AVERROR_BUG;
    skip_bits_long(gbc, used);
    if (outcome == 1 || outcome == 2) {
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid %s-golomb code at %s: %s.\n",
               sign ? "se" : "ue", name, outcome == 2 ? "more than 31 zeroes" : "bitstream ended");
        return AVERROR_INVALIDDATA;
    }
    av_unused int64_t value = sign ? (int32_t)field : (int64_t)field;
    CBS_TRACE_READ_END();
    if (outcome == 3) {
        vive_cbs_range(ctx, name, sign, field, minimum, maximum);
        return AVERROR_INVALIDDATA;
    }
    uint32_t bits = field;
    memcpy(out, &bits, sizeof(bits));
    return 0;
}

int ff_cbs_read_ue_golomb(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name,
                          const int *subscripts, uint32_t *out, uint32_t minimum, uint32_t maximum)
{
    return vive_cbs_read(ctx, gbc, name, subscripts, out, 0, minimum, maximum);
}

int ff_cbs_read_se_golomb(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name,
                          const int *subscripts, int32_t *out, int32_t minimum, int32_t maximum)
{
    return vive_cbs_read(ctx, gbc, name, subscripts, out, 1, minimum, maximum);
}

static int vive_cbs_write(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                          const int *subscripts, uint32_t field, int sign, uint32_t minimum, uint32_t maximum)
{
    uint64_t zeros, bits, outcome;
    av_unused int64_t value = sign ? (int32_t)field : (int64_t)field;
    CBS_TRACE_WRITE_START();
    if (!vive_cbs_write_golomb(field, sign, minimum, maximum, put_bits_left(pbc), &zeros, &bits, &outcome))
        return AVERROR_BUG;
    if (outcome == 3) {
        vive_cbs_range(ctx, name, sign, field, minimum, maximum);
        return AVERROR_INVALIDDATA;
    }
    av_assert0(outcome != 2);
    if (outcome == 1)
        return AVERROR(ENOSPC);
    put_bits(pbc, zeros, 0);
    if (zeros == 31)
        put_bits32(pbc, bits);
    else
        put_bits(pbc, zeros + 1, bits);
    CBS_TRACE_WRITE_END();
    return 0;
}

int ff_cbs_write_ue_golomb(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                           const int *subscripts, uint32_t value, uint32_t minimum, uint32_t maximum)
{
    return vive_cbs_write(ctx, pbc, name, subscripts, value, 0, minimum, maximum);
}

int ff_cbs_write_se_golomb(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                           const int *subscripts, int32_t value, int32_t minimum, int32_t maximum)
{
    return vive_cbs_write(ctx, pbc, name, subscripts, value, 1, minimum, maximum);
}

int ff_cbs_h2645_payload_extension_present(GetBitContext *gbc, uint32_t payload_size, int cur_pos)
{
    uint64_t present;
    vive_cbs_tail((uintptr_t)gbc, payload_size, (uint32_t)cur_pos, 3, 7, &present);
    return present;
}

int ff_cbs_h2645_read_more_rbsp_data(GetBitContext *gbc)
{
    uint64_t present;
    vive_cbs_tail((uintptr_t)gbc, (uint32_t)get_bits_left(gbc), 0, 0, 8, &present);
    return present;
}
