/* SPDX-License-Identifier: LGPL-2.1-or-later */

bool wmt_clear(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    clear_codec_buffers(s);
    return true;
}

bool wmt_reset(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    reset_codec(s);
    return true;
}

bool wmt_seek(uint64_t raw, uint64_t seek)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->seekable_tile = seek;
    return true;
}

bool wmt_ac(uint64_t raw, uint64_t at, uint64_t *next)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    decode_ac_filter(s);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_multi(uint64_t raw, uint64_t at, uint64_t *next)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    decode_mclms(s);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_cascade_header(uint64_t raw, uint64_t at, uint64_t *next, uint64_t *accepted)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    *accepted = !decode_cdlms(s);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_lpc(uint64_t raw, uint64_t at, uint64_t *next)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    decode_lpc(s);
    avpriv_request_sample(s->avctx, "Expect wrong output since inverse LPC filter");
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_ready(uint64_t raw, uint64_t *order)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    *order = s->cdlms[0][0].order;
    return true;
}

bool wmt_wait(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    av_frame_unref(s->frame);
    return true;
}

bool wmt_raw(uint64_t raw, uint64_t ch, uint64_t at, uint64_t count, uint64_t bits, uint64_t *next)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    wmall_read_raw(s, ch, count, bits);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_residue(uint64_t raw, uint64_t ch, uint64_t at, uint64_t count, uint64_t *next)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    skip_bits_long(&s->gb, at - get_bits_count(&s->gb));
    decode_channel_residues(s, ch, count);
    *next = get_bits_count(&s->gb);
    return true;
}

bool wmt_adapt(uint64_t raw, uint64_t ch, uint64_t high)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    wmall_change_speed(s, ch, high);
    return true;
}

bool wmt_cascade(uint64_t raw, uint64_t ch, uint64_t count, uint64_t wide)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    wmall_cascade(s, ch, 0, count, wide);
    return true;
}

bool wmt_zero(uint64_t raw, uint64_t ch, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    memset(s->channel_residues[ch], 0, count * sizeof(int32_t));
    return true;
}

bool wmt_apply_multi(uint64_t raw, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    revert_mclms(s, count);
    return true;
}

bool wmt_apply_stereo(uint64_t raw, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    revert_inter_ch_decorr(s, count);
    return true;
}

bool wmt_apply_ac(uint64_t raw, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    revert_acfilter(s, count);
    return true;
}

bool wmt_scale(uint64_t raw, uint64_t count, uint64_t quant)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    return vive_wmall_dequantize(WMALL_BYTES(s->channel_residues),
        s->num_channels, sizeof(s->channel_residues[0]), count, quant, HAVE_BIGENDIAN);
}

bool wmt_write(uint64_t raw, uint64_t ch, uint64_t count, uint64_t pad, uint64_t wide)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    uint8_t *dst = wide ? (uint8_t *)s->samples_32[ch] : (uint8_t *)s->samples_16[ch];
    if (!vive_wmall_pcm((const uint8_t *)s->channel_residues[ch], sizeof(s->channel_residues[ch]),
                         dst, count * (wide ? 4 : 2), count, pad, wide, HAVE_BIGENDIAN))
        return false;
    if (wide) s->samples_32[ch] += count;
    else      s->samples_16[ch] += count;
    return true;
}

static int decode_subframe(WmallDecodeCtx *s)
{
    uint8_t channels[4 * WMALL_MAX_CHANNELS];
    uint64_t count, mask, done, next, status;
    s->subframe_offset = get_bits_count(&s->gb);
    for (int ch = 0; ch < s->num_channels; ++ch) {
        const WmallChannelCtx *c = &s->channel[ch];
        AV_WL16(channels + 4 * ch, c->decoded_samples);
        AV_WL16(channels + 4 * ch + 2, c->decoded_samples < s->samples_per_frame ?
                c->subframe_len[c->cur_subframe] : 0);
    }
    av_assert0(vive_wmall_tile_group(channels, sizeof(channels), s->num_channels, s->samples_per_frame,
                                    &count, &mask, &done));
    s->channels_for_cur_subframe = 0;
    for (int ch = 0; ch < s->num_channels; ++ch) {
        if (mask & (1u << ch)) {
            s->channel_indexes_for_cur_subframe[s->channels_for_cur_subframe++] = ch;
            s->channel[ch].decoded_samples = AV_RL16(channels + 4 * ch);
        }
    }
    if (done)
        s->parsed_all_subframes = 1;
    av_assert0(vive_wmall_decode_tile((uintptr_t)s, WMALL_INPUT(&s->gb), &s->do_arith_coding, 5,
        (uint8_t *)&s->movave_scaling, 2 * sizeof(int), WMALL_BYTES(s->is_channel_coded), WMALL_CURSOR(&s->gb),
        count, s->num_channels, mask, s->bits_per_sample, s->bV3RTM, HAVE_BIGENDIAN, &next, &status));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    if (status == 2) {
        avpriv_request_sample(s->avctx, "Arithmetic coding");
        return AVERROR_PATCHWELCOME;
    }
    if (status) return status == 3 ? -1 : AVERROR_INVALIDDATA;
    for (int i = 0; i < s->channels_for_cur_subframe; ++i) {
        WmallChannelCtx *c = &s->channel[s->channel_indexes_for_cur_subframe[i]];
        if (c->cur_subframe >= c->num_subframes) return AVERROR_INVALIDDATA;
        ++c->cur_subframe;
    }
    return 0;
}
