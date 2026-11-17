/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool wmf_prepare(uint64_t raw, uint64_t size, uint64_t *status)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->frame->nb_samples = size;
    int ret = ff_get_buffer(s->avctx, s->frame, 0);
    if (ret >= 0)
        for (int ch = 0; ch < s->num_channels; ++ch) {
            s->samples_16[ch] = (int16_t *)s->frame->extended_data[ch];
            s->samples_32[ch] = (int32_t *)s->frame->extended_data[ch];
        }
    *status = (uint64_t)(int64_t)ret;
    return true;
}

bool wmf_tiles(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *status)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    *status = (uint64_t)(int64_t)decode_tilehdr(s);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmf_subframe(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *status)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    *status = (uint64_t)(int64_t)decode_subframe(s);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmf_gain(uint64_t raw, uint64_t val)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->drc_gain = val;
    return true;
}

bool wmf_size(uint64_t raw, uint64_t val)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->frame->nb_samples = (int)val;
    return true;
}

bool wmf_drop(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    av_frame_unref(s->frame);
    return true;
}

bool wmf_lost(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->packet_loss = 1;
    return true;
}

bool wmf_begin(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->parsed_all_subframes = 0;
    for (int i = 0; i < s->num_channels; ++i) {
        s->channel[i].decoded_samples = 0;
        s->channel[i].cur_subframe = 0;
    }
    return true;
}

bool wmf_tile_state(uint64_t raw, uint64_t *done, uint64_t *decoded)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    *done = s->parsed_all_subframes;
    *decoded = s->channel[0].decoded_samples;
    return true;
}

bool wmf_prefix(uint64_t raw, uint64_t valid)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    if (s->frame->nb_samples) s->frame->nb_samples = valid;
    return true;
}

bool wmf_full(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->skip_frame = 0;
    return true;
}

bool wmf_commit(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    ++s->frame_num;
    return true;
}

static int decode_frame(WmallDecodeCtx *s)
{
    uint64_t next, result;
    av_assert0(vive_wmall_decode_frame((uintptr_t)s, WMALL_INPUT(&s->gb), WMALL_CURSOR(&s->gb),
        s->samples_per_frame, s->len_prefix, s->log2_frame_size, s->frame_offset,
        s->dynamic_range_compression, (uint64_t)(int64_t)AVERROR_INVALIDDATA, &next, &result));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    return (int)(int64_t)result;
}
