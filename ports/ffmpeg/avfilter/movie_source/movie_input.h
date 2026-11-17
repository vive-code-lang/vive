/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct MovieTokens { char *first, *next; } MovieTokens;

static AVStream *vmi_stream(uint64_t host, uint64_t index) { return vm_movie(host)->format_ctx->streams[index]; }

bool vmi_note(uint64_t h, uint64_t reason, uint64_t token, uint64_t a, uint64_t b)
{
    AVFilterContext *ctx = vm_ctx(h);
    const MovieContext *m = ctx->priv;
    const char *text = (const char *)(uintptr_t)token;
    switch (reason) {
    case 1: av_log(ctx, AV_LOG_ERROR, "No %s stream with index '%d' found\n", av_get_media_type_string((int)a), (int)b); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Invalid stream specifier \"%s\"\n", text); break;
    case 3: av_log(ctx, AV_LOG_WARNING, "Ambiguous stream specifier \"%s\", using #%d\n", text, (int)a); break;
    case 4: av_log(ctx, AV_LOG_WARNING, "Stream specifier \"%s\" %s\n", text, a ? "matched only already used streams" : "did not match any stream"); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Stream specifier \"%s\" matched a %s stream,currently unsupported by libavfilter\n", text, av_get_media_type_string(vmi_stream(h, a)->codecpar->codec_type)); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "Failed to find any codec\n"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Failed to open codec\n"); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "No filename provided!\n"); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Loop with several streams is currently unsupported\n"); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "Failed to avformat_open_input '%s'\n", m->file_name); break;
    case 11: av_log(ctx, AV_LOG_WARNING, "Failed to find stream info\n"); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "%s: seek value overflow with start_time:%"PRId64" seek_point:%"PRId64"\n", m->file_name, (int64_t)a, (int64_t)b); break;
    case 13: av_log(ctx, AV_LOG_ERROR, "%s: could not seek to position %"PRId64"\n", m->file_name, (int64_t)a); break;
    case 14: av_log(ctx, AV_LOG_VERBOSE, "seek_point:%"PRIi64" format_name:%s file_name:%s stream_index:%d\n", m->seek_point, m->format_name, m->file_name, m->stream_index); break;
    }
    return true;
}
bool vmi_save_seek(uint64_t h, uint64_t stamp) { vm_movie(h)->seek_point = (int64_t)stamp; return true; }
bool vmi_open(uint64_t h, uint64_t *r)
{
    MovieContext *m = vm_movie(h);
    const AVInputFormat *fmt = m->format_name ? av_find_input_format(m->format_name) : NULL;
    *r = avformat_open_input(&m->format_ctx, m->file_name, fmt, &m->format_opts);
    return true;
}
bool vmi_probe(uint64_t h, uint64_t *r) { *r = avformat_find_stream_info(vm_movie(h)->format_ctx, NULL); return true; }
bool vmi_file_state(uint64_t h, uint64_t *start, uint64_t *streams)
{
    AVFormatContext *f = vm_movie(h)->format_ctx;
    *start = f->start_time; *streams = f->nb_streams;
    return true;
}
bool vmi_initial_seek(uint64_t h, uint64_t stamp, uint64_t *r)
{
    return vm_seek(h, -1, stamp, AVSEEK_FLAG_BACKWARD, r);
}
bool vmi_discard(uint64_t h, uint64_t i) { vmi_stream(h, i)->discard = AVDISCARD_ALL; return true; }
bool vmi_new_packet(uint64_t h) { MovieContext *m = vm_movie(h); m->pkt = av_packet_alloc(); return m->pkt != NULL; }
bool vmi_new_streams(uint64_t h, uint64_t count)
{
    MovieContext *m = vm_movie(h);
    m->st = av_calloc(count, sizeof(*m->st));
    if (m->st) m->vive_nb_streams = count;
    return m->st != NULL;
}
bool vmi_next_spec(uint64_t cursor, uint64_t *token)
{
    MovieTokens *tokens = (MovieTokens *)(uintptr_t)cursor;
    *token = (uintptr_t)av_strtok(tokens->first, "+", &tokens->next);
    tokens->first = NULL;
    return true;
}
bool vmi_direct_spec(uint64_t token, uint64_t *yes, uint64_t *type, uint64_t *id)
{
    const char *spec = (const char *)(uintptr_t)token;
    return vive_movie_default_spec((const uint8_t *)spec, strlen(spec), AVMEDIA_TYPE_VIDEO,
                                   AVMEDIA_TYPE_AUDIO, yes, type, id);
}
bool vmi_best(uint64_t h, uint64_t type, uint64_t id, uint64_t *r)
{
    *r = av_find_best_stream(vm_movie(h)->format_ctx, (int)type, (int)id, -1, NULL, 0);
    return true;
}
bool vmi_match(uint64_t h, uint64_t token, uint64_t i, uint64_t *r, uint64_t *free)
{
    AVStream *s = vmi_stream(h, i);
    *r = avformat_match_stream_specifier(vm_movie(h)->format_ctx, s, (char *)(uintptr_t)token);
    *free = s->discard == AVDISCARD_ALL;
    return true;
}
bool vmi_type(uint64_t h, uint64_t i, uint64_t *r)
{
    enum AVMediaType t = vmi_stream(h, i)->codecpar->codec_type;
    *r = t == AVMEDIA_TYPE_VIDEO || t == AVMEDIA_TYPE_AUDIO; return true;
}
bool vmi_time_base(uint64_t h, uint64_t i, uint64_t *n, uint64_t *d)
{
    AVRational tb = vmi_stream(h, i)->time_base; *n = tb.num; *d = tb.den; return true;
}
bool vmi_bind(uint64_t h, uint64_t i, uint64_t id, uint64_t threshold)
{
    MovieStream *out = vm_stream(h, i);
    out->st = vmi_stream(h, id);
    out->st->discard = AVDISCARD_DEFAULT;
    out->discontinuity_threshold = (int64_t)threshold;
    return true;
}
bool vmi_new_frame(uint64_t h, uint64_t i) { MovieStream *s = vm_stream(h, i); s->frame = av_frame_alloc(); return s->frame != NULL; }
bool vmi_new_map(uint64_t h, uint64_t count)
{
    MovieContext *m = vm_movie(h);
    m->out_index = av_calloc(count, sizeof(*m->out_index));
    m->max_stream_index = count - 1;
    return m->out_index != NULL;
}
bool vmi_map(uint64_t h, uint64_t i, uint64_t out) { vm_movie(h)->out_index[i] = (int)out; return true; }
bool vmi_selected(uint64_t h, uint64_t i, uint64_t *id, uint64_t *guess)
{
    AVStream *st = vm_stream(h, i)->st;
    *id = st->index;
    *guess = st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO && !KNOWN(&st->codecpar->ch_layout);
    return true;
}
bool vmi_append(uint64_t h, uint64_t i, uint64_t *r)
{
    AVFilterPad pad = { .type = vm_stream(h, i)->st->codecpar->codec_type,
                        .name = av_asprintf("out%d", (int)i),
                        .config_props = movie_config_output_props };
    *r = pad.name ? ff_append_outpad_free_name(vm_ctx(h), &pad) : AVERROR(ENOMEM);
    return true;
}
bool vmi_guess(uint64_t h, uint64_t i, uint64_t *r)
{
    AVChannelLayout *layout = &vm_stream(h, i)->st->codecpar->ch_layout, guessed = { 0 };
    av_channel_layout_default(&guessed, layout->nb_channels);
    if (!KNOWN(&guessed))
        av_log(vm_ctx(h), AV_LOG_WARNING, "Channel layout is not set in stream %d, and could not be guessed from the number of channels (%d)\n", (int)i, layout->nb_channels);
    else {
        char name[256];
        av_channel_layout_describe(&guessed, name, sizeof(name));
        av_log(vm_ctx(h), AV_LOG_WARNING, "Channel layout is not set in output stream %d, guessed channel layout is '%s'\n", (int)i, name);
    }
    *r = av_channel_layout_copy(layout, &guessed);
    av_channel_layout_uninit(&guessed);
    return true;
}
bool vmi_decoder(uint64_t h, uint64_t i, uint64_t *r)
{
    *r = (uintptr_t)avcodec_find_decoder(vm_stream(h, i)->st->codecpar->codec_id); return true;
}
bool vmi_new_decoder(uint64_t h, uint64_t i, uint64_t codec)
{
    MovieStream *s = vm_stream(h, i);
    s->codec_ctx = avcodec_alloc_context3((const AVCodec *)(uintptr_t)codec);
    if (!s->codec_ctx) return false;
    s->codec_ctx->opaque = s;
    s->codec_ctx->get_buffer2 = get_buffer;
    return true;
}
bool vmi_parameters(uint64_t h, uint64_t i, uint64_t *r)
{
    MovieStream *s = vm_stream(h, i);
    *r = avcodec_parameters_to_context(s->codec_ctx, s->st->codecpar);
    return true;
}
bool vmi_threads(uint64_t h, uint64_t *r) { *r = ff_filter_get_nb_threads(vm_ctx(h)); return true; }
bool vmi_start(uint64_t h, uint64_t i, uint64_t codec, uint64_t threads, uint64_t *r)
{
    MovieStream *s = vm_stream(h, i);
    s->codec_ctx->pkt_timebase = s->st->time_base;
    s->codec_ctx->thread_count = (int)threads;
    *r = avcodec_open2(s->codec_ctx, (const AVCodec *)(uintptr_t)codec, NULL);
    return true;
}
bool vmi_release_decoder(uint64_t h, uint64_t i) { avcodec_free_context(&vm_stream(h, i)->codec_ctx); return true; }
bool vmi_release_frame(uint64_t h, uint64_t i) { av_frame_free(&vm_stream(h, i)->frame); return true; }
bool vmi_release_packet(uint64_t h) { av_packet_free(&vm_movie(h)->pkt); return true; }
bool vmi_release_maps(uint64_t h) { MovieContext *m = vm_movie(h); av_freep(&m->st); av_freep(&m->out_index); m->vive_nb_streams = 0; return true; }
bool vmi_close(uint64_t h) { avformat_close_input(&vm_movie(h)->format_ctx); return true; }

static av_cold int movie_common_init(AVFilterContext *ctx)
{
    MovieContext *m = ctx->priv;
    char fallback[16];
    MovieTokens tokens = { .first = m->stream_specs };
    uint64_t r, count;
    if (!tokens.first) {
        snprintf(fallback, sizeof(fallback), "d%c%d", !strcmp(ctx->filter->name, "amovie") ? 'a' : 'v', m->stream_index);
        tokens.first = fallback;
    }
    if (!vive_movie_output_count((const uint8_t *)tokens.first, strlen(tokens.first), &count)) return AVERROR_BUG;
    return vive_movie_init((uintptr_t)ctx, (uintptr_t)&tokens, count,
                           !!m->file_name, m->loop_count, av_double2int(m->seek_point_d), m->discontinuity_threshold,
                           m->dec_threads, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_BUG, AVERROR_PATCHWELCOME, &r)
           ? (int)(int64_t)r : AVERROR_BUG;
}
static av_cold void movie_uninit(AVFilterContext *ctx)
{
    vive_movie_uninit((uintptr_t)ctx, ((MovieContext *)ctx->priv)->vive_nb_streams);
}
