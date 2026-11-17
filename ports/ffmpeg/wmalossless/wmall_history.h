/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool wmh_clear_fixed(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    memset(s->acfilter_coeffs, 0, sizeof(s->acfilter_coeffs));
    memset(s->acfilter_prevvalues, 0, sizeof(s->acfilter_prevvalues));
    memset(s->lpc_coefs, 0, sizeof(s->lpc_coefs));
    memset(s->mclms_coeffs, 0, sizeof(s->mclms_coeffs));
    memset(s->mclms_coeffs_cur, 0, sizeof(s->mclms_coeffs_cur));
    memset(s->mclms_prevvalues, 0, sizeof(s->mclms_prevvalues));
    memset(s->mclms_updates, 0, sizeof(s->mclms_updates));
    return true;
}

bool wmh_clear_stage(uint64_t raw, uint64_t ch, uint64_t level)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    memset(s->cdlms[ch][level].coefs, 0, sizeof(s->cdlms[ch][level].coefs));
    memset(s->cdlms[ch][level].lms_prevvalues, 0, sizeof(s->cdlms[ch][level].lms_prevvalues));
    memset(s->cdlms[ch][level].lms_updates, 0, sizeof(s->cdlms[ch][level].lms_updates));
    return true;
}

bool wmh_reset_stage(uint64_t raw, uint64_t ch, uint64_t level)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->cdlms[ch][level].recent = s->cdlms[ch][level].order;
    return true;
}

bool wmh_reset_transient(uint64_t raw, uint64_t ch, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->channel[ch].transient_counter = count;
    s->transient[ch] = 1;
    s->transient_pos[ch] = 0;
    return true;
}

bool wmh_clear_average(uint64_t raw, uint64_t ch)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    s->ave_sum[ch] = 0;
    return true;
}

static void clear_codec_buffers(WmallDecodeCtx *s)
{
    uint64_t age;
    av_assert0(vive_wmall_filter_history((uintptr_t)s, (const uint8_t *)s->cdlms_ttl, sizeof(s->cdlms_ttl),
        s->num_channels, s->samples_per_frame, s->mclms_order, 0, HAVE_BIGENDIAN, &age));
}

static void reset_codec(WmallDecodeCtx *s)
{
    uint64_t age;
    av_assert0(vive_wmall_filter_history((uintptr_t)s, (const uint8_t *)s->cdlms_ttl, sizeof(s->cdlms_ttl),
        s->num_channels, s->samples_per_frame, s->mclms_order, 1, HAVE_BIGENDIAN, &age));
    s->mclms_recent = age;
}
