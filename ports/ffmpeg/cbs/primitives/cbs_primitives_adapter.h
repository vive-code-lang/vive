/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_primitives.h>

#if CBS_TRACE
static void vive_cbs_trace_line(CodedBitstreamContext *ctx, GetBitContext *reader,
                                const uint8_t *data, size_t bytes, int endpoint, uint64_t cap,
                                int length, const char *str, const int *subscripts, int64_t value)
{
    uint8_t name[256], bits[256];
    uint64_t start, pad;
    int count = subscripts ? subscripts[0] : 0;
    av_assert0(value >= INT_MIN && value <= UINT32_MAX && (unsigned)length < sizeof(bits));
    av_assert0(vive_cbs_trace_bits(data, bytes, endpoint, cap, length, !reader,
                                   bits, sizeof(bits), &start));
    if (reader)
        skip_bits_long(reader, length);
    av_assert0(count >= 0);
    av_assert0(vive_cbs_trace_name((const uint8_t *)str, strlen(str),
                                   count ? (const uint8_t *)(subscripts + 1) : NULL,
                                   (size_t)count * sizeof(int), HAVE_BIGENDIAN, length,
                                   name, sizeof(name), &pad));
    av_log(ctx->log_ctx, ctx->trace_level, "%-10d  %s%*s = %"PRId64"\n",
           (int)start, name, (int)pad, bits, value);
}
#endif

void CBS_FUNC(trace_read_log)(void *trace_context, GetBitContext *gbc, int length,
                              const char *str, const int *subscripts, int64_t value)
{
#if CBS_TRACE
    size_t bytes = length ? get_bits_bytesize(gbc, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE : 0;
    uint64_t cap = (UNCHECKED_BITSTREAM_READER || CACHED_BITSTREAM_READER)
                   ? UINT64_MAX : (uint64_t)gbc->size_in_bits + 8;
    vive_cbs_trace_line(trace_context, gbc, gbc->buffer, bytes, get_bits_count(gbc),
                        cap, length, str, subscripts, value);
#endif
}

void CBS_FUNC(trace_write_log)(void *trace_context, PutBitContext *pbc, int length,
                               const char *str, const int *subscripts, int64_t value)
{
#if CBS_TRACE
    if (length > 0) {
        PutBitContext flush = *pbc;
        flush_put_bits(&flush);
    }
    int position = put_bits_count(pbc);
    size_t bytes = length ? ((size_t)position + 7) / 8 : 0;
    vive_cbs_trace_line(trace_context, NULL, pbc->buf, bytes, position,
                        position, length, str, subscripts, value);
#endif
}

#if CBS_READ || CBS_WRITE
static int vive_cbs_scalar_range(CodedBitstreamContext *ctx, const char *name, int sign,
                                 uint32_t value, uint32_t min, uint32_t max)
{
    if (sign)
        av_log(ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRId32", but must be in [%"PRId32",%"PRId32"].\n",
               name, (int32_t)value, (int32_t)min, (int32_t)max);
    else
        av_log(ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRIu32", but must be in [%"PRIu32",%"PRIu32"].\n",
               name, value, min, max);
    return AVERROR_INVALIDDATA;
}
#endif

#if CBS_READ
static int vive_cbs_read_scalar(CodedBitstreamContext *ctx, GetBitContext *gbc, int width,
                                const char *name, const int *subscripts, void *out,
                                int sign, uint32_t min, uint32_t max)
{
    uint64_t field, outcome;
    CBS_TRACE_READ_START();
    av_assert0(width > 0 && width <= 32);
    if (!vive_cbs_scalar_read(gbc->buffer, get_bits_bytesize(gbc, 1), get_bits_count(gbc),
                              gbc->size_in_bits, width, sign, min, max, &field, &outcome))
        return AVERROR_BUG;
    if (outcome == 1) {
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid value at %s: bitstream ended.\n", name);
        return AVERROR_INVALIDDATA;
    }
    skip_bits_long(gbc, width);
    av_unused int64_t value = sign ? (int32_t)field : (int64_t)field;
    CBS_TRACE_READ_END();
    if (outcome == 2)
        return vive_cbs_scalar_range(ctx, name, sign, field, min, max);
    uint32_t bits = field;
    memcpy(out, &bits, sizeof(bits));
    return 0;
}

int CBS_FUNC(read_unsigned)(CodedBitstreamContext *ctx, GetBitContext *gbc, int width,
                            const char *name, const int *subscripts, uint32_t *out,
                            uint32_t min, uint32_t max)
{
    return vive_cbs_read_scalar(ctx, gbc, width, name, subscripts, out, 0, min, max);
}

int CBS_FUNC(read_simple_unsigned)(CodedBitstreamContext *ctx, GetBitContext *gbc, int width,
                                   const char *name, uint32_t *out)
{
    return vive_cbs_read_scalar(ctx, gbc, width, name, NULL, out, 0, 0, UINT32_MAX);
}

int CBS_FUNC(read_signed)(CodedBitstreamContext *ctx, GetBitContext *gbc, int width,
                          const char *name, const int *subscripts, int32_t *out,
                          int32_t min, int32_t max)
{
    return vive_cbs_read_scalar(ctx, gbc, width, name, subscripts, out, 1, min, max);
}
#endif

#if CBS_WRITE
static int vive_cbs_write_scalar(CodedBitstreamContext *ctx, PutBitContext *pbc, int width,
                                 const char *name, const int *subscripts, uint32_t raw,
                                 int sign, int simple, uint32_t min, uint32_t max)
{
    uint64_t field, outcome;
    CBS_TRACE_WRITE_START();
    av_assert0(width > 0 && width <= 32);
    if (!vive_cbs_scalar_write(raw, width, FFMAX(put_bits_left(pbc), 0), sign, simple, min, max,
                               &field, &outcome))
        return AVERROR_BUG;
    if (outcome == 2)
        return vive_cbs_scalar_range(ctx, name, sign, raw, min,
                                     simple ? MAX_UINT_BITS(width) : max);
    if (outcome == 1)
        return AVERROR(ENOSPC);
    put_bits63(pbc, width, field);
    av_unused int64_t value = sign ? (int32_t)raw : (int64_t)raw;
    CBS_TRACE_WRITE_END();
    return 0;
}

int CBS_FUNC(write_unsigned)(CodedBitstreamContext *ctx, PutBitContext *pbc, int width,
                             const char *name, const int *subscripts, uint32_t value,
                             uint32_t min, uint32_t max)
{
    return vive_cbs_write_scalar(ctx, pbc, width, name, subscripts, value, 0, 0, min, max);
}

int CBS_FUNC(write_simple_unsigned)(CodedBitstreamContext *ctx, PutBitContext *pbc, int width,
                                    const char *name, uint32_t value)
{
    return vive_cbs_write_scalar(ctx, pbc, width, name, NULL, value, 0, 1, 0, 0);
}

int CBS_FUNC(write_signed)(CodedBitstreamContext *ctx, PutBitContext *pbc, int width,
                           const char *name, const int *subscripts, int32_t value,
                           int32_t min, int32_t max)
{
    return vive_cbs_write_scalar(ctx, pbc, width, name, subscripts, value, 1, 0, min, max);
}
#endif
