/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_swr_queue_reset(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->in_buffer_index = s->in_buffer_count = s->resample_in_constraint = 0;
    memset(s->in.ch, 0, sizeof(s->in.ch));
    memset(s->out.ch, 0, sizeof(s->out.ch));
    return true;
}

bool ff_vive_swr_temp_release(uint64_t ctx, uint64_t slot)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AudioData *temps[] = { &s->postin, &s->midbuf, &s->preout, &s->in_buffer,
                           &s->silence, &s->drop_temp, &s->dither.noise, &s->dither.temp };
    free_temp(temps[slot]);
    return true;
}

bool ff_vive_swr_layout_release(uint64_t ctx, uint64_t slot)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AVChannelLayout *layouts[] = { &s->in_ch_layout, &s->out_ch_layout, &s->used_ch_layout,
                                   &s->user_in_chlayout, &s->user_out_chlayout, &s->user_used_chlayout };
    av_channel_layout_uninit(layouts[slot]);
    return true;
}

bool ff_vive_swr_converter_release(uint64_t ctx, uint64_t slot)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AudioConvert **converters[] = { &s->in_convert, &s->out_convert, &s->full_convert };
    swri_audio_convert_free(converters[slot]);
    return true;
}

bool ff_vive_swr_matrix_release(uint64_t ctx)
{
    swri_rematrix_free(swr_stream_ctx(ctx));
    return true;
}

bool ff_vive_swr_reset_flush(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->delayed_samples_fixup = 0;
    s->flushed = 0;
    return true;
}

bool ff_vive_swr_read_context(uint64_t owner, uint64_t *ctx)
{
    *ctx = (uintptr_t)*(SwrContext **)(uintptr_t)owner;
    return true;
}

bool ff_vive_swr_set_context(uint64_t owner, uint64_t ctx)
{
    *(SwrContext **)(uintptr_t)owner = swr_stream_ctx(ctx);
    return true;
}

bool ff_vive_swr_allocate_context(uint64_t *ctx)
{
    *ctx = (uintptr_t)swr_alloc();
    return true;
}

bool ff_vive_swr_release_context(uint64_t owner)
{
    av_freep((void *)(uintptr_t)owner);
    return true;
}

bool ff_vive_swr_has_engine(uint64_t ctx, uint64_t *yes)
{
    *yes = !!swr_stream_ctx(ctx)->resampler;
    return true;
}

bool ff_vive_swr_logging(uint64_t ctx, uint64_t level, uint64_t parent)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->log_level_offset = level;
    s->log_ctx = (void *)(uintptr_t)parent;
    return true;
}

bool ff_vive_swr_option_layout(uint64_t ctx, uint64_t which, uint64_t layout, uint64_t *code)
{
    *code = av_opt_set_chlayout(swr_stream_ctx(ctx), which ? "ichl" : "ochl", swr_stream_layout(layout), 0);
    return true;
}

bool ff_vive_swr_option_validate(uint64_t ctx, uint64_t direction, uint64_t layout, uint64_t *code)
{
    *code = swri_check_chlayout(swr_stream_ctx(ctx), swr_stream_layout(layout), direction ? "ichl" : "ochl");
    return true;
}

bool ff_vive_swr_option_int(uint64_t ctx, uint64_t which, uint64_t value, uint64_t *code)
{
    static const char *const keys[] = { "osf", "osr", "isf", "isr" };
    *code = av_opt_set_int(swr_stream_ctx(ctx), keys[which], (int64_t)value, 0);
    return true;
}

bool ff_vive_swr_option_error(uint64_t ctx)
{
    av_log(swr_stream_ctx(ctx), AV_LOG_ERROR, "Failed to set option\n");
    return true;
}

bool ff_vive_swr_map_locked(uint64_t ctx, uint64_t *yes)
{
    *yes = !!swr_stream_ctx(ctx)->in_convert;
    return true;
}

bool ff_vive_swr_commit_map(uint64_t ctx, uint64_t map)
{
    swr_stream_ctx(ctx)->channel_map = (const int *)(uintptr_t)map;
    return true;
}

bool ff_vive_swr_layout_warning(uint64_t ctx, uint64_t layout, uint64_t name, uint64_t valid)
{
    char description[1024] = "";
    if (valid)
        av_channel_layout_describe(swr_stream_layout(layout), description, sizeof(description));
    av_log(swr_stream_ctx(ctx), AV_LOG_WARNING, "%s channel layout \"%s\" is invalid or unsupported.\n",
           (const char *)(uintptr_t)name, description);
    return true;
}

bool ff_vive_swr_audio_count(uint64_t audio, uint64_t *channels)
{
    *channels = swr_stream_audio(audio)->ch_count;
    return true;
}

bool ff_vive_swr_commit_format(uint64_t audio, uint64_t fmt, uint64_t width, uint64_t planar)
{
    AudioData *a = swr_stream_audio(audio);
    a->fmt = fmt;
    a->bps = width;
    a->planar = planar;
    return true;
}
