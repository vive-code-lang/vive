/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#define VIVE_FFMPEG_FLAC_ENCODE_ADAPTER_H
#include "flac_encode_vive.h"
#include "lpc_arithmetic.h"

static FlacEncodeContext *flac_context(uint64_t raw)
{
    return (FlacEncodeContext *)(uintptr_t)raw;
}

bool ff_vive_flac_set_plane(uint64_t raw, uint64_t channel, uint64_t bits,
                            uint64_t wasted, uint64_t rice)
{
    FlacSubframe *sub = &flac_context(raw)->frame.subframes[channel];
    sub->obits = bits;
    sub->wasted = wasted;
    sub->rc.coding_mode = rice;
    return true;
}

bool ff_vive_flac_unpack_plane(uint64_t raw, uint64_t channel, const uint8_t *src,
                               size_t size, uint64_t depth, uint64_t rice)
{
    FlacEncodeContext *s = flac_context(raw);
    int32_t *samples = s->frame.subframes[channel].samples;
    ff_vive_flac_set_plane(raw, channel, depth, 0, rice);
    return vive_flac_enc_unpack(src, size, (uint8_t *)samples,
                                (size_t)s->frame.blocksize * sizeof(*samples),
                                s->channels, channel, depth, HAVE_BIGENDIAN);
}

bool ff_vive_flac_stereo_planes(uint64_t raw, uint64_t depth, uint64_t requested,
                                uint64_t *mode)
{
    FlacFrame *f = &flac_context(raw)->frame;
    size_t plane = (size_t)f->blocksize * sizeof(*f->subframes[0].samples);
    return vive_flac_enc_stereo((uint8_t *)f->subframes[0].samples, plane,
                                (uint8_t *)f->subframes[1].samples, plane,
                                (uint8_t *)f->samples_33bps, (size_t)f->blocksize * sizeof(*f->samples_33bps),
                                depth, requested, HAVE_BIGENDIAN, mode);
}

bool ff_vive_flac_trim_plane(uint64_t raw, uint64_t channel, uint64_t bits, uint64_t *shift)
{
    FlacFrame *f = &flac_context(raw)->frame;
    int32_t *samples = f->subframes[channel].samples;
    return vive_flac_enc_wasted((uint8_t *)samples, (size_t)f->blocksize * sizeof(*samples),
                                (const uint8_t *)f->samples_33bps,
                                (size_t)f->blocksize * sizeof(*f->samples_33bps),
                                bits, HAVE_BIGENDIAN, shift);
}

static int vive_flac_prepare(FlacEncodeContext *s, const AVFrame *frame)
{
    const uint8_t *src = frame->extended_data[0];
    size_t size = (size_t)frame->nb_samples * s->channels * av_get_bytes_per_sample(frame->format);
    AVBufferRef *owner = av_frame_get_plane_buffer(frame, 0);
    uintptr_t at = (uintptr_t)src;
    uint64_t mode;
    if (!owner || at < (uintptr_t)owner->data || at - (uintptr_t)owner->data > owner->size ||
        size > owner->size - (at - (uintptr_t)owner->data))
        return AVERROR_INVALIDDATA;
    if (!vive_flac_enc_planes((uintptr_t)s, src, size, s->channels, s->avctx->bits_per_raw_sample,
                              s->options.ch_mode, &mode))
        return AVERROR_INVALIDDATA;
    s->frame.ch_mode = mode;
    return 0;
}

bool ff_vive_flac_model_plane(uint64_t raw, uint64_t ch, uint64_t *bits)
{
    FlacEncodeContext *s = flac_context(raw);
    FlacFrame *f = &s->frame;
    FlacSubframe *sub = &f->subframes[ch];
    const CompressionOptions *o = &s->options;
    size_t n = f->blocksize;
    uint64_t kind, order, shift, porder;
    if (!vive_flac_subframe_model((uint8_t *)sub->samples, n * sizeof(*sub->samples),
            (const uint8_t *)f->samples_33bps, n * sizeof(*f->samples_33bps),
            (uint8_t *)sub->residual, n * sizeof(*sub->residual),
            (uint8_t *)sub->rc.params, sizeof(sub->rc.params),
            (uint8_t *)sub->coefs, sizeof(sub->coefs),
            (uint8_t *)s->rice_sums, sizeof(s->rice_sums),
            s->model_scratch, s->model_scratch_size,
            n, sub->obits, sub->wasted, f->verbatim_only, o->lpc_type, o->lpc_passes,
            o->lpc_coeff_precision, o->min_prediction_order, o->max_prediction_order,
            o->prediction_order_method, o->min_partition_order, o->max_partition_order,
            o->exact_rice_parameters, o->multi_dim_quant, sub->rc.coding_mode, HAVE_BIGENDIAN,
            s->lpc_arithmetic, &kind, &order, &shift, &porder, bits))
        return false;
    sub->type_code = kind;
    sub->order = order;
    sub->shift = shift;
    sub->rc.porder = porder;
    return true;
}

static int encode_frame(FlacEncodeContext *s)
{
    uint64_t bytes;
    if (!vive_flac_enc_measure((uintptr_t)s, s->frame.blocksize, s->samplerate,
                               s->frame_count, s->channels, AVERROR_BUG, &bytes))
        return AVERROR_INVALIDDATA;
    return (int)bytes;
}

bool ff_vive_flac_write_plane(uint64_t raw, uint64_t channel, uint8_t *dst, size_t capacity,
                              uint64_t pos, uint64_t *end)
{
    FlacEncodeContext *s = flac_context(raw);
    FlacFrame *f = &s->frame;
    FlacSubframe *sub = &f->subframes[channel];
    size_t n = f->blocksize;
    return vive_flac_write_subframe(dst, capacity,
               (const uint8_t *)sub->residual, n * sizeof(*sub->residual),
               (const uint8_t *)f->samples_33bps, n * sizeof(*f->samples_33bps),
               (const uint8_t *)sub->coefs, sizeof(sub->coefs),
               (const uint8_t *)sub->rc.params, sizeof(sub->rc.params),
               pos, n, sub->type_code, sub->obits, sub->wasted, s->options.lpc_coeff_precision,
               sub->shift, sub->rc.coding_mode, sub->rc.porder, HAVE_BIGENDIAN, end);
}

static int write_frame(FlacEncodeContext *s, AVPacket *packet)
{
    uint64_t size;
    if (!vive_flac_enc_serialize((uintptr_t)s, packet->data, packet->size, s->frame.blocksize,
                                 s->samplerate, s->channels, s->frame.ch_mode, s->bps_code,
                                 s->frame_count, &size))
        return AVERROR_INVALIDDATA;
    return size;
}

static int vive_flac_checksum(FlacEncodeContext *s, const uint8_t *samples)
{
    size_t input_size = (size_t)s->frame.blocksize * s->channels *
                        av_get_bytes_per_sample(s->avctx->sample_fmt);
    uint8_t *scratch = NULL;
    size_t capacity = 0;
    uint64_t reserve, used, copied;
    for (;;) {
        if (!vive_flac_enc_digest(samples, input_size, scratch, capacity,
                                  s->avctx->bits_per_raw_sample, HAVE_BIGENDIAN,
                                  &reserve, &used, &copied))
            return AVERROR_EXTERNAL;
        if (!reserve)
            break;
        av_fast_malloc(&s->md5_buffer, &s->md5_buffer_size, reserve);
        if (!s->md5_buffer)
            return AVERROR(ENOMEM);
        scratch = s->md5_buffer;
        capacity = reserve;
    }
    av_md5_update(s->md5ctx, copied ? scratch : samples, used);
    return 0;
}
#endif
