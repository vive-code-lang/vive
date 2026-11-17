/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

bool vmo_file_alloc(uint64_t *mux)
{
    *mux = (uintptr_t)mux_alloc();
    return true;
}

bool vmo_file_times(uint64_t q, uint64_t *start, uint64_t *stop, uint64_t *duration)
{
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *start = options->start_time;
    *stop = options->stop_time;
    *duration = options->recording_time;
    return true;
}

bool vmo_file_log_time(uint64_t m, uint64_t both)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    if (both)
        av_log(mux, AV_LOG_WARNING, "-t and -to cannot be used together; using -t.\n");
    else
        av_log(mux, AV_LOG_ERROR, "-to value smaller than -ss; aborting.\n");
    return true;
}

bool vmo_file_limits(uint64_t m, uint64_t q, uint64_t duration)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    mux->of.recording_time = (int64_t)duration;
    mux->of.start_time = options->start_time;
    mux->limit_filesize = options->limit_filesize;
    av_dict_copy(&mux->opts, options->g->format_opts, 0);
    return true;
}

bool vmo_file_dash(uint64_t u, uint64_t *yes)
{
    const char *name = (const char *)(uintptr_t)u;
    *yes = !strcmp(name, "-");
    return true;
}

bool vmo_file_pipe(uint64_t *url)
{
    *url = (uintptr_t)"pipe:";
    return true;
}

bool vmo_file_format(uint64_t m, uint64_t q, uint64_t u, uint64_t *ctx, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    const char *name = (const char *)(uintptr_t)u;
    AVFormatContext *oc;
    int ret = avformat_alloc_output_context2(&oc, NULL, options->format, name);
    if (!oc)
        av_log(mux, AV_LOG_FATAL, "Error initializing the muxer for %s: %s\n", name, av_err2str(ret));
    *ctx = (uintptr_t)oc;
    *code = ret;
    return true;
}

bool vmo_file_ready(uint64_t m, uint64_t c)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    mux->fc = ctx;
    av_strlcat(mux->log_name, "/", sizeof(mux->log_name));
    av_strlcat(mux->log_name, ctx->oformat->name, sizeof(mux->log_name));
    ctx->interrupt_callback = int_cb;
    return true;
}

bool vmo_file_duration(uint64_t c, uint64_t duration)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    ctx->duration = (int64_t)duration;
    return true;
}

bool vmo_file_bitexact(uint64_t q, uint64_t *forced)
{
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *forced = options->bitexact;
    return true;
}

bool vmo_file_force_bitexact(uint64_t m, uint64_t c)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    ctx->flags |= AVFMT_FLAG_BITEXACT;
    mux->of.bitexact = 1;
    return true;
}

bool vmo_file_infer_bitexact(uint64_t m, uint64_t c)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    mux->of.bitexact = check_opt_bitexact(ctx, mux->opts, "fflags", AVFMT_FLAG_BITEXACT);
    return true;
}

bool vmo_file_scheduler(uint64_t m, uint64_t c, uint64_t s, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    Scheduler *scheduler = (Scheduler *)(uintptr_t)s;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = sch_add_mux(scheduler, muxer_thread, mux_check_init, mux, !strcmp(ctx->oformat->name, "rtp"), options->thread_queue_size);
    return true;
}

bool vmo_file_bind_scheduler(uint64_t m, uint64_t s, uint64_t idx)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    Scheduler *scheduler = (Scheduler *)(uintptr_t)s;
    mux->sch = scheduler;
    mux->sch_idx = (int)idx;
    return true;
}

bool vmo_file_streams(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = create_streams(mux, options);
    return true;
}

bool vmo_file_check_used(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = check_avoptions_used(options->g->codec_opts, mux->enc_opts_used, mux, 0);
    av_dict_free(&mux->enc_opts_used);
    return true;
}

bool vmo_file_flags(uint64_t c, uint64_t *need_number, uint64_t *no_file, uint64_t *image)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    *need_number = !!(ctx->oformat->flags & AVFMT_NEEDNUMBER);
    *no_file = !!(ctx->oformat->flags & AVFMT_NOFILE);
    *image = !strcmp(ctx->oformat->name, "image2");
    return true;
}

bool vmo_file_numbered(uint64_t u, uint64_t *yes)
{
    const char *name = (const char *)(uintptr_t)u;
    *yes = av_filename_number_test(name);
    return true;
}

bool vmo_file_format_url(uint64_t c, uint64_t *url)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    *url = (uintptr_t)ctx->url;
    return true;
}

bool vmo_file_bad_pattern(uint64_t m, uint64_t c)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    av_log(mux, AV_LOG_FATAL,
           "Output filename '%s' does not contain a numeric pattern like "
           "'%%d', which is required by output format '%s'.\n", ctx->url, ctx->oformat->name);
    return true;
}

bool vmo_file_overwrite(uint64_t u, uint64_t *code)
{
    const char *name = (const char *)(uintptr_t)u;
    *code = assert_file_overwrite(name);
    return true;
}

bool vmo_file_open(uint64_t m, uint64_t c, uint64_t u, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    const char *name = (const char *)(uintptr_t)u;
    int ret = avio_open2(&ctx->pb, name, AVIO_FLAG_WRITE, &ctx->interrupt_callback, &mux->opts);
    if (ret < 0)
        av_log(mux, AV_LOG_FATAL, "Error opening output %s: %s\n", name, av_err2str(ret));
    *code = ret;
    return true;
}

bool vmo_file_preload_requested(uint64_t q, uint64_t *yes)
{
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *yes = !!options->mux_preload;
    return true;
}

bool vmo_file_preload(uint64_t m, uint64_t q)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    av_dict_set_int(&mux->opts, "preload", options->mux_preload * AV_TIME_BASE, 0);
    return true;
}

bool vmo_file_delay(uint64_t c, uint64_t q)
{
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    ctx->max_delay = (int)(options->mux_max_delay * AV_TIME_BASE);
    return true;
}

bool vmo_file_copy_meta(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = copy_meta(mux, options);
    return true;
}

bool vmo_file_groups(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = of_add_groups(mux, options);
    return true;
}

bool vmo_file_programs(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = of_add_programs(mux, options);
    return true;
}

bool vmo_file_metadata(uint64_t m, uint64_t c, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = of_add_metadata(&mux->of, ctx, options);
    return true;
}

bool vmo_file_dispositions(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = set_dispositions(mux, options);
    return true;
}

bool vmo_file_keyframes(uint64_t m, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = process_forced_keyframes(mux, options);
    return true;
}

bool vmo_file_sync(uint64_t m, uint64_t c, uint64_t q, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    AVFormatContext *ctx = (AVFormatContext *)(uintptr_t)c;
    const OptionsContext *options = (const OptionsContext *)(uintptr_t)q;
    *code = setup_sync_queues(mux, ctx, options->shortest_buf_duration * AV_TIME_BASE, options->shortest);
    return true;
}

bool vmo_file_report(uint64_t m, uint64_t stage)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    static const char *const msg[] = {
        "Error setting output stream dispositions\n", "Error processing forced keyframes\n", "Error setting up output sync queues\n"
    };
    av_log(mux, AV_LOG_FATAL, "%s", msg[stage]);
    return true;
}

bool vmo_file_store_url(uint64_t m, uint64_t u)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    const char *name = (const char *)(uintptr_t)u;
    mux->of.url = name;
    return true;
}

bool vmo_file_stream_count(uint64_t m, uint64_t *n)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    *n = mux->of.nb_streams;
    return true;
}

bool vmo_file_stream(uint64_t m, uint64_t i, uint64_t *stream, uint64_t *encoded)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    OutputStream *ost = mux->of.streams[i];
    *stream = (uintptr_t)ost;
    *encoded = !!ost->enc;
    return true;
}

bool vmo_file_stream_init(uint64_t m, uint64_t t, uint64_t *code)
{
    Muxer *mux = (Muxer *)(uintptr_t)m;
    OutputStream *stream = (OutputStream *)(uintptr_t)t;
    *code = of_stream_init(&mux->of, stream, NULL);
    return true;
}
