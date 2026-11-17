/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cbs_av1_fields_api.h"

enum AV1FieldCoding { AV1_UVLC, AV1_LEB, AV1_NS, AV1_INCREMENT };

static int vive_av1_field_range(CodedBitstreamContext *ctx, const char *name,
                                uint32_t value, uint32_t low, uint32_t high)
{
    av_log(ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRIu32", but must be in [%"PRIu32",%"PRIu32"].\n",
           name, value, low, high);
    return AVERROR_INVALIDDATA;
}

#if CBS_READ
static int vive_av1_read_field(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name,
                               const int *subscripts, unsigned coding, uint32_t low, uint32_t high, uint64_t *out)
{
    static const char *const types[] = {"uvlc code", "leb128", "non-symmetric value", "increment value"};
    GetBitContext peek = *gbc;
    int left = FFMAX(get_bits_left(gbc), 0), width = FFMIN(left, 64);
    uint64_t window = width ? get_bits64(&peek, width) << (64-width) : 0;
    uint64_t value, used, reason;
    CBS_TRACE_READ_START();
    if (!VIVE_CBS_ROOT(av1_field_read)(coding, window, left, low, high, &value, &used, &reason))
        return AVERROR_BUG;
    skip_bits_long(gbc, used);
    if (reason == 1)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid %s at %s: bitstream ended.\n", types[coding], name);
    else if (reason == 2)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Thirty-two zero bits in %s uvlc code: considered invalid due "
               "to conflicting standard and reference decoder behaviour.\n", name);
    else if (reason == 0 || reason == 3) {
        CBS_TRACE_READ_END();
        if (reason == 3)
            return vive_av1_field_range(ctx, name, value, low, high);
        *out = value;
        return 0;
    }
    return AVERROR_INVALIDDATA;
}

static int cbs_av1_read_uvlc(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name,
                             uint32_t *write_to, uint32_t low, uint32_t high)
{
    uint64_t value;
    int ret = vive_av1_read_field(ctx, gbc, name, NULL, AV1_UVLC, low, high, &value);
    if (ret >= 0) *write_to = value;
    return ret;
}

static int cbs_av1_read_leb128(CodedBitstreamContext *ctx, GetBitContext *gbc, const char *name, uint64_t *write_to)
{
    return vive_av1_read_field(ctx, gbc, name, NULL, AV1_LEB, 0, 0, write_to);
}

static int cbs_av1_read_ns(CodedBitstreamContext *ctx, GetBitContext *gbc, uint32_t n,
                           const char *name, const int *subscripts, uint32_t *write_to)
{
    uint64_t value;
    int ret = vive_av1_read_field(ctx, gbc, name, subscripts, AV1_NS, 0, n, &value);
    if (ret >= 0) *write_to = value;
    return ret;
}

static int cbs_av1_read_increment(CodedBitstreamContext *ctx, GetBitContext *gbc, uint32_t low,
                                  uint32_t high, const char *name, uint32_t *write_to)
{
    uint64_t value;
    int ret = vive_av1_read_field(ctx, gbc, name, NULL, AV1_INCREMENT, low, high, &value);
    if (ret >= 0) *write_to = value;
    return ret;
}

typedef struct { CodedBitstreamContext *ctx; GetBitContext *bits; } ViveAV1FieldReader;

bool CBS_AV1_READ_PREFIX(uint64_t job, uint64_t limit, uint64_t *status, uint64_t *length)
{
    ViveAV1FieldReader *r = (ViveAV1FieldReader *)(uintptr_t)job;
    uint32_t n = 0;
    *status = cbs_av1_read_increment(r->ctx, r->bits, 0, limit, "subexp_more_bits", &n);
    *length = n;
    return true;
}

bool CBS_AV1_READ_SUFFIX(uint64_t job, uint64_t top, uint64_t width, uint64_t max, uint64_t *status, uint64_t *value)
{
    ViveAV1FieldReader *r = (ViveAV1FieldReader *)(uintptr_t)job;
    uint32_t n = 0;
    *status = top ? cbs_av1_read_ns(r->ctx, r->bits, max, "subexp_final_bits", NULL, &n)
                  : CBS_FUNC(read_simple_unsigned)(r->ctx, r->bits, width, "subexp_bits", &n);
    *value = n;
    return true;
}

static int cbs_av1_read_subexp(CodedBitstreamContext *ctx, GetBitContext *gbc, uint32_t maximum,
                               const char *name, const int *subscripts, uint32_t *write_to)
{
    ViveAV1FieldReader r = {ctx, gbc};
    uint64_t value, status;
    CBS_TRACE_READ_START();
    if (!VIVE_CBS_ROOT(av1_sub_read)((uintptr_t)&r, maximum, &value, &status)) return AVERROR_BUG;
    if ((int64_t)status < 0) return (int)status;
    CBS_TRACE_READ_END_VALUE_ONLY();
    *write_to = value;
    return status;
}
#endif

#if CBS_WRITE
static int vive_av1_write_field(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                                const int *subscripts, unsigned coding, uint32_t low, uint32_t high, uint64_t value)
{
    uint64_t bits, used, reason;
    CBS_TRACE_WRITE_START();
    if (!VIVE_CBS_ROOT(av1_field_write)(coding, value, FFMAX(put_bits_left(pbc), 0), low, high,
                                        &bits, &used, &reason))
        return AVERROR_BUG;
    if (used) put_bits64(pbc, used, bits);
    if (reason == 3) return vive_av1_field_range(ctx, name, value, low, high);
    if (reason == 5) return AVERROR(ENOSPC);
    if (reason == 6) {
        av_log(ctx->log_ctx, AV_LOG_ERROR, "OBU is too large for fixed length size field (%d > %d).\n", (int)bits, (int)high);
        return AVERROR(EINVAL);
    }
    CBS_TRACE_WRITE_END();
    return 0;
}

static int cbs_av1_write_uvlc(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                              uint32_t value, uint32_t low, uint32_t high)
{
    return vive_av1_write_field(ctx, pbc, name, NULL, AV1_UVLC, low, high, value);
}

static int cbs_av1_write_leb128(CodedBitstreamContext *ctx, PutBitContext *pbc, const char *name,
                                uint64_t value, int fixed_length)
{
    return vive_av1_write_field(ctx, pbc, name, NULL, AV1_LEB, 0, fixed_length, value);
}

static int cbs_av1_write_ns(CodedBitstreamContext *ctx, PutBitContext *pbc, uint32_t n,
                            const char *name, const int *subscripts, uint32_t value)
{
    return vive_av1_write_field(ctx, pbc, name, subscripts, AV1_NS, 0, n, value);
}

static int cbs_av1_write_increment(CodedBitstreamContext *ctx, PutBitContext *pbc, uint32_t low,
                                   uint32_t high, const char *name, uint32_t value)
{
    return vive_av1_write_field(ctx, pbc, name, NULL, AV1_INCREMENT, low, high, value);
}

typedef struct { CodedBitstreamContext *ctx; PutBitContext *bits; } ViveAV1FieldWriter;
bool CBS_AV1_WRITE_PREFIX(uint64_t job, uint64_t limit, uint64_t length, uint64_t *status)
{
    ViveAV1FieldWriter *w = (ViveAV1FieldWriter *)(uintptr_t)job;
    *status = cbs_av1_write_increment(w->ctx, w->bits, 0, limit, "subexp_more_bits", length);
    return true;
}

bool CBS_AV1_WRITE_SUFFIX(uint64_t job, uint64_t top, uint64_t width, uint64_t max, uint64_t value, uint64_t *status)
{
    ViveAV1FieldWriter *w = (ViveAV1FieldWriter *)(uintptr_t)job;
    *status = top ? cbs_av1_write_ns(w->ctx, w->bits, max, "subexp_final_bits", NULL, value)
                  : CBS_FUNC(write_simple_unsigned)(w->ctx, w->bits, width, "subexp_bits", value);
    return true;
}

static int cbs_av1_write_subexp(CodedBitstreamContext *ctx, PutBitContext *pbc, uint32_t maximum,
                                const char *name, const int *subscripts, uint32_t value)
{
    ViveAV1FieldWriter w = {ctx, pbc};
    uint64_t status;
    CBS_TRACE_WRITE_START();
    if (!VIVE_CBS_ROOT(av1_sub_write)((uintptr_t)&w, maximum, value, 1, &status)) return AVERROR_BUG;
    if (status == 1) return vive_av1_field_range(ctx, name, value, 0, maximum);
    if ((int64_t)status < 0) return (int)status;
    CBS_TRACE_WRITE_END_VALUE_ONLY();
    return status;
}
#endif
