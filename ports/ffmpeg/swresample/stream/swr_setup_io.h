/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Field projection and libavutil lifetime / registration boundaries used during swr_init. */
bool ff_vive_swr_init_given(uint64_t ctx, uint64_t *in, uint64_t *out, uint64_t *in_rate, uint64_t *out_rate)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *in = (int)s->in_sample_fmt;
    *out = (int)s->out_sample_fmt;
    *in_rate = s->in_sample_rate;
    *out_rate = s->out_sample_rate;
    return true;
}

bool ff_vive_swr_layouts(uint64_t ctx, uint64_t *ui, uint64_t *uo, uint64_t *uu,
                         uint64_t *ai, uint64_t *ao, uint64_t *au)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *ui = (uintptr_t)&s->user_in_chlayout;
    *uo = (uintptr_t)&s->user_out_chlayout;
    *uu = (uintptr_t)&s->user_used_chlayout;
    *ai = (uintptr_t)&s->in_ch_layout;
    *ao = (uintptr_t)&s->out_ch_layout;
    *au = (uintptr_t)&s->used_ch_layout;
    return true;
}

static AVChannelLayout *swr_stream_layout(uint64_t ptr) { return (AVChannelLayout *)(uintptr_t)ptr; }

bool ff_vive_swr_layout_info(uint64_t layout, uint64_t *valid, uint64_t *count, uint64_t *order)
{
    AVChannelLayout *l = swr_stream_layout(layout);
    *valid = av_channel_layout_check(l);
    *count = l->nb_channels;
    *order = l->order;
    return true;
}

bool ff_vive_swr_layout_check(uint64_t ctx, uint64_t layout, uint64_t kind, uint64_t *value)
{
    *value = swri_check_chlayout(swr_stream_ctx(ctx), swr_stream_layout(layout), kind ? "output" : "input");
    return true;
}

bool ff_vive_swr_layout_copy(uint64_t dest, uint64_t src, uint64_t *value)
{
    *value = av_channel_layout_copy(swr_stream_layout(dest), swr_stream_layout(src));
    return true;
}

bool ff_vive_swr_layout_reset(uint64_t layout)
{
    av_channel_layout_uninit(swr_stream_layout(layout));
    return true;
}

bool ff_vive_swr_layout_default(uint64_t layout, uint64_t channels)
{
    av_channel_layout_default(swr_stream_layout(layout), channels);
    return true;
}

bool ff_vive_swr_layout_compare(uint64_t a, uint64_t b, uint64_t *different)
{
    *different = !!av_channel_layout_compare(swr_stream_layout(a), swr_stream_layout(b));
    return true;
}

bool ff_vive_swr_channel_counts(uint64_t ctx, uint64_t inc, uint64_t outc)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->in.ch_count = inc;
    s->out.ch_count = outc;
    return true;
}

bool ff_vive_swr_setup_options(uint64_t ctx, uint64_t *requested, uint64_t *engine,
                               uint64_t *volume, uint64_t *custom, uint64_t *flags)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *requested = (int)s->int_sample_fmt;
    *engine = s->engine;
    *volume = av_float2int(s->rematrix_volume);
    *custom = s->rematrix_custom;
    *flags = s->flags;
    return true;
}

bool ff_vive_swr_setup_defaults(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->int_sample_fmt = s->user_int_sample_fmt;
    s->dither.method = s->user_dither_method;
    return true;
}

bool ff_vive_swr_setup_engine(uint64_t ctx, uint64_t engine)
{
    SwrContext *s = swr_stream_ctx(ctx);
#if CONFIG_LIBSOXR
    s->resampler = engine == SWR_ENGINE_SOXR ? &swri_soxr_resampler : &swri_resampler;
#else
    s->resampler = &swri_resampler;
#endif
    return true;
}

bool ff_vive_swr_select_internal(uint64_t ctx, uint64_t format, uint64_t rematrix)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->int_sample_fmt = format;
    s->rematrix = rematrix;
    av_log(s, AV_LOG_DEBUG, "Using %s internally between filters\n", av_get_sample_fmt_name(s->int_sample_fmt));
    return true;
}

bool ff_vive_swr_init_diagnostic(uint64_t ctx, uint64_t kind, uint64_t arg)
{
    SwrContext *s = swr_stream_ctx(ctx);
    char in[1024], out[1024];
    switch (kind) {
    case 0: av_log(s, AV_LOG_ERROR, "Requested input sample format %d is invalid\n", (int)arg); break;
    case 1: av_log(s, AV_LOG_ERROR, "Requested output sample format %d is invalid\n", (int)arg); break;
    case 2: av_log(s, AV_LOG_ERROR, "Requested input sample rate %d is invalid\n", (int)arg); break;
    case 3: av_log(s, AV_LOG_ERROR, "Requested output sample rate %d is invalid\n", (int)arg); break;
    case 4: av_log(s, AV_LOG_ERROR, "Requested resampling engine is unavailable\n"); break;
    case 5: av_log(s, AV_LOG_ERROR, "Requested sample format %s is not supported internally, s16p/s32p/s64p/fltp/dblp are supported\n", av_get_sample_fmt_name(arg)); break;
    case 6: av_log(s, AV_LOG_ERROR, "Failed to initialize resampler\n"); break;
    case 7: av_log(s, AV_LOG_ERROR, "Resampling only supported with internal s16p/s32p/fltp/dblp\n"); break;
    case 8: av_log(s, AV_LOG_ERROR, "Input channel count and layout are unset\n"); break;
    case 9:
        av_channel_layout_describe(&s->in_ch_layout, in, sizeof(in));
        av_log(s, AV_LOG_ERROR, "Input channel layout %s mismatches specified channel count %d\n", in, (int)arg);
        break;
    case 10:
        av_channel_layout_describe(&s->in_ch_layout, in, sizeof(in));
        av_channel_layout_describe(&s->out_ch_layout, out, sizeof(out));
        av_log(s, AV_LOG_ERROR, "Rematrix is needed between %s and %s but there is not enough information to do it\n", in, out);
        break;
    }
    return true;
}

bool ff_vive_swr_open_filter(uint64_t ctx, uint64_t *success)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->resample = s->resampler->init(s->resample, s->out_sample_rate, s->in_sample_rate, s->filter_size,
                                     s->phase_shift, s->linear_interp, s->cutoff, s->int_sample_fmt,
                                     s->filter_type, s->kaiser_beta, s->precision, s->cheby, s->exact_rational);
    *success = !!s->resample;
    return true;
}

bool ff_vive_swr_close_filter(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->resampler->free(&s->resample);
    return true;
}

bool ff_vive_swr_base_planes(uint64_t ctx, uint64_t *input, uint64_t *output,
                             uint64_t *queue, uint64_t *silence, uint64_t *drop)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *input = (uintptr_t)&s->in;
    *output = (uintptr_t)&s->out;
    *queue = (uintptr_t)&s->in_buffer;
    *silence = (uintptr_t)&s->silence;
    *drop = (uintptr_t)&s->drop_temp;
    return true;
}

bool ff_vive_swr_set_channels(uint64_t audio, uint64_t count)
{
    swr_stream_audio(audio)->ch_count = count;
    return true;
}

bool ff_vive_swr_setup_dither(uint64_t ctx, uint64_t *result)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *result = swri_dither_init(s, s->out_sample_fmt, s->int_sample_fmt);
    return true;
}

bool ff_vive_swr_dither_kind(uint64_t ctx, uint64_t *kind)
{
    *kind = swr_stream_ctx(ctx)->dither.method;
    return true;
}

bool ff_vive_swr_channel_map(uint64_t ctx, uint64_t *map)
{
    *map = (uintptr_t)swr_stream_ctx(ctx)->channel_map;
    return true;
}

bool ff_vive_swr_new_converter(uint64_t ctx, uint64_t which, uint64_t dest, uint64_t src,
                               uint64_t channels, uint64_t map, uint64_t *exists)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AudioConvert **slots[] = { &s->full_convert, &s->in_convert, &s->out_convert };
    *slots[which] = swri_audio_convert_alloc(dest, src, channels, (const int *)(uintptr_t)map, 0);
    *exists = !!*slots[which];
    return true;
}

bool ff_vive_swr_noise_float(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->dither.noise.bps = 4;
    s->dither.noise.fmt = AV_SAMPLE_FMT_FLTP;
    s->dither.noise_scale = 1;
    return true;
}

bool ff_vive_swr_setup_matrix(uint64_t ctx, uint64_t *code)
{
    *code = swri_rematrix_init(swr_stream_ctx(ctx));
    return true;
}

bool ff_vive_swr_set_order(uint64_t ctx, uint64_t first)
{
    swr_stream_ctx(ctx)->resample_first = first;
    return true;
}

bool ff_vive_swr_init_clocks(uint64_t ctx, uint64_t *sample_stamp, uint64_t *first, uint64_t *current,
                             uint64_t *async, uint64_t *minimum, uint64_t *maximum)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *sample_stamp = s->firstpts_in_samples;
    *first = s->firstpts;
    *current = s->outpts;
    *async = av_float2int(s->async);
    *minimum = av_float2int(s->min_compensation);
    *maximum = av_float2int(s->max_soft_compensation);
    return true;
}

bool ff_vive_swr_publish_clocks(uint64_t ctx, uint64_t first, uint64_t current, uint64_t async,
                                uint64_t minimum, uint64_t maximum)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->firstpts = first;
    s->outpts = current;
    s->async = av_int2float(async);
    s->min_compensation = av_int2float(minimum);
    s->max_soft_compensation = av_int2float(maximum);
    return true;
}
