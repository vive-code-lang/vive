/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "als_transform_exports.h"

typedef struct ALSCorrelation {
    ALSDecContext *ctx;
    ALSBlockData *block;
} ALSCorrelation;

bool ff_vive_als_correlation_message(uint64_t h, uint64_t event, uint64_t a, uint64_t b)
{
    ALSCorrelation *job = (void *)(uintptr_t)h;
    ALSDecContext *c = job->ctx;
    switch (event) {
    case 0: av_log(c->avctx, AV_LOG_ERROR, "Invalid master channel.\n"); break;
    case 1: av_log(c->avctx, AV_LOG_ERROR, "Damaged channel data.\n"); break;
    case 2: av_log(c->avctx, AV_LOG_WARNING, "Invalid channel correlation.\n"); break;
    case 3: av_log(c->avctx, AV_LOG_ERROR, "end %td smaller than time diff index %d.\n", (ptrdiff_t)a, (int)b); break;
    case 4: {
        size_t extent = (size_t)c->avctx->ch_layout.nb_channels * (c->sconf.frame_length + c->sconf.max_order);
        uintptr_t start = (uintptr_t)c->raw_buffer;
        av_log(c->avctx, AV_LOG_ERROR, "sample pointer range [%p, %p] not contained in raw_buffer [%p, %p].\n",
               (void *)(start + a*4), (void *)(start + b*4), (void *)start, (void *)(start + extent*4));
        break;
    }
    }
    return true;
}
bool ff_vive_als_correlation_bind(uint64_t h, uint64_t channel, uint64_t offset)
{
    ALSCorrelation *j = (void *)(uintptr_t)h;
    ALSBlockData *b = j->block;
    ALSDecContext *s = j->ctx;
    b->const_block = s->const_block + channel;
    b->shift_lsbs = s->shift_lsbs + channel;
    b->opt_order = s->opt_order + channel;
    b->store_prev_samples = s->store_prev_samples + channel;
    b->use_ltp = s->use_ltp + channel;
    b->ltp_lag = s->ltp_lag + channel;
    b->ltp_gain = s->ltp_gain[channel];
    b->lpc_cof = s->lpc_cof[channel];
    b->quant_cof = s->quant_cof[channel];
    b->raw_samples = s->raw_samples[channel] + offset;
    return true;
}
static int read_channel_data(ALSDecContext *s, ALSChannelData *cd, int channel)
{
    ALSCorrelation job = {s,NULL};
    unsigned n = s->avctx->ch_layout.nb_channels;
    GetBitContext *g = &s->gb;
    uint64_t pos, code;
    if (!vive_als_channel_data((uintptr_t)&job, g->buffer, get_bits_bytesize(g,1),
                               (uint8_t *)cd, n*sizeof(*cd), get_bits_count(g), g->size_in_bits,
                               n, channel, s->ltp_lag_length, HAVE_BIGENDIAN, AVERROR_INVALIDDATA, &pos, &code))
        return AVERROR_INVALIDDATA;
    skip_bits_long(g, (int)pos - get_bits_count(g));
    return (int)code;
}
static int revert_channel_correlation(ALSDecContext *s, ALSBlockData *b, ALSChannelData **cd,
                                      int *visited, unsigned offset, int channel)
{
    ALSCorrelation job = {s,b};
    unsigned n = s->avctx->ch_layout.nb_channels, stride = s->sconf.frame_length + s->sconf.max_order;
    uint64_t code;
    return vive_als_restore_channels((uintptr_t)&job, (uint8_t *)s->raw_buffer, (size_t)n*stride*4,
                                     (const uint8_t *)cd[0], (size_t)n*n*sizeof(**cd), (uint8_t *)visited, n*sizeof(int),
                                     n, channel, s->sconf.max_order, stride, offset, b->block_length, HAVE_BIGENDIAN,
                                     AVERROR_INVALIDDATA, &code) ? (int)code : AVERROR_INVALIDDATA;
}
bool ff_vive_als_float_order(uint64_t h, uint64_t *value)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    *value = s->mlz->bitstream_order;
    return true;
}
bool ff_vive_als_float_select(uint64_t h, uint64_t value)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    s->mlz->bitstream_order = value;
    return true;
}
bool ff_vive_als_float_shape(uint64_t h, uint64_t channel, uint64_t samples, uint64_t *zeros, uint64_t *lowest)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    return vive_als_plane_shape((const uint8_t *)s->raw_samples[channel], samples*4, samples, HAVE_BIGENDIAN, zeros, lowest);
}
bool ff_vive_als_float_flush(uint64_t h)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    ff_mlz_flush_dict(s->mlz);
    return true;
}
bool ff_vive_als_float_acf(uint64_t h, uint64_t channel, uint64_t fraction)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    s->acf[channel] = (SoftFloat_IEEE754){.mant=fraction};
    return true;
}
bool ff_vive_als_float_unpack(uint64_t h, uint64_t pos, uint8_t *dst, size_t bytes, uint64_t *end, uint64_t *count)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    GetBitContext cursor = s->gb;
    skip_bits_long(&cursor, (int)pos - get_bits_count(&cursor));
    *count = ff_mlz_decompression(s->mlz, &cursor, bytes, dst);
    *end = get_bits_count(&cursor);
    return true;
}
bool ff_vive_als_float_plane(uint64_t h, uint64_t channel, uint64_t pos, uint64_t limit, uint64_t samples,
                             uint64_t acf, uint64_t highest, uint64_t part_a, uint64_t shift,
                             uint64_t *end, uint64_t *issue, uint64_t *actual, uint64_t *expected)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    size_t bytes = samples*4;
    return vive_als_float_plane(h, s->gb.buffer, get_bits_bytesize(&s->gb,1),
                                (uint8_t *)s->raw_samples[channel], bytes,
                                (uint8_t *)s->raw_mantissa[channel], bytes,
                                (uint8_t *)s->nbits, bytes, s->larray, bytes,
                                pos, limit, samples, acf, highest, part_a, shift, HAVE_BIGENDIAN,
                                end, issue, actual, expected);
}
bool ff_vive_als_float_error(uint64_t h, uint64_t actual, uint64_t expected)
{
    ALSDecContext *s = (void *)(uintptr_t)h;
    av_log(s->avctx, AV_LOG_ERROR, "Error in MLZ decompression (%" PRId32 ", %d).\n", (int32_t)actual, (int)expected);
    return true;
}
static int read_diff_float_data(ALSDecContext *s, unsigned random)
{
    unsigned n = s->avctx->ch_layout.nb_channels;
    GetBitContext *g = &s->gb;
    uint64_t pos, code;
    if (!vive_als_float_frame((uintptr_t)s, g->buffer, get_bits_bytesize(g,1),
                              (uint8_t *)s->last_acf_mantissa, n*sizeof(int), (uint8_t *)s->shift_value, n*sizeof(int),
                              (uint8_t *)s->last_shift_value, n*sizeof(int), get_bits_count(g), g->size_in_bits,
                              n, s->cur_frame_length, random ? 1 : !s->frame_id ? 2 : 0, HAVE_BIGENDIAN, AVERROR_INVALIDDATA, &pos, &code))
        return AVERROR_INVALIDDATA;
    skip_bits_long(g, (int)pos - get_bits_count(g));
    return (int)code;
}
