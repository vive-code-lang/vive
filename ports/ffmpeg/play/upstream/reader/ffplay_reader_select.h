/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */

bool ffplay_reader_make_wait(uint64_t job, uint64_t *error)
{
    FFplayReader *r = ffplay_reader(job);
    r->wait = SDL_CreateMutex();
    if (!r->wait) {
        av_log(NULL, AV_LOG_FATAL, "SDL_CreateMutex(): %s\n", SDL_GetError());
        *error = AVERROR(ENOMEM);
        return false;
    }
    memset(r->selected, -1, sizeof(r->selected));
    r->is->eof = 0;
    return true;
}

bool ffplay_reader_make_packet(uint64_t job, uint64_t *error)
{
    FFplayReader *r = ffplay_reader(job);
    r->pkt = av_packet_alloc();
    if (!r->pkt) {
        av_log(NULL, AV_LOG_FATAL, "Could not allocate packet.\n");
        *error = AVERROR(ENOMEM);
        return false;
    }
    return true;
}

bool ffplay_reader_make_context(uint64_t job, uint64_t *error)
{
    FFplayReader *r = ffplay_reader(job);
    r->ic = avformat_alloc_context();
    if (!r->ic) {
        av_log(NULL, AV_LOG_FATAL, "Could not allocate context.\n");
        *error = AVERROR(ENOMEM);
        return false;
    }
    r->ic->interrupt_callback = (AVIOInterruptCB){ decode_interrupt_cb, r->is };
    return true;
}

bool ffplay_reader_has_scan_option(void)
{
    return av_dict_get(format_opts, "scan_all_pmts", NULL, AV_DICT_MATCH_CASE) != NULL;
}

bool ffplay_reader_add_scan_option(void)
{
    av_dict_set(&format_opts, "scan_all_pmts", "1", AV_DICT_DONT_OVERWRITE);
    return true;
}

bool ffplay_reader_remove_scan_option(void)
{
    av_dict_set(&format_opts, "scan_all_pmts", NULL, AV_DICT_MATCH_CASE);
    return true;
}

bool ffplay_reader_open_input(uint64_t job, uint64_t *code)
{
    FFplayReader *r = ffplay_reader(job);
    *code = avformat_open_input(&r->ic, r->is->filename, r->is->iformat, &format_opts);
    return true;
}

bool ffplay_reader_input_error(uint64_t job, uint64_t code)
{
    print_error(ffplay_reader(job)->is->filename, (int)code);
    return true;
}

bool ffplay_reader_check_options(uint64_t *code)
{
    remove_avoptions(&format_opts, codec_opts);
    *code = check_avoptions(format_opts);
    return true;
}

bool ffplay_reader_adopt(uint64_t job, uint64_t *generate, uint64_t *discover)
{
    FFplayReader *r = ffplay_reader(job);
    r->is->ic = r->ic;
    *generate = genpts;
    *discover = find_stream_info;
    return true;
}

bool ffplay_reader_generate_pts(uint64_t job)
{
    ffplay_reader(job)->ic->flags |= AVFMT_FLAG_GENPTS;
    return true;
}

bool ffplay_reader_stream_counts(uint64_t job, uint64_t *streams, uint64_t *types)
{
    *streams = ffplay_reader(job)->ic->nb_streams;
    *types = AVMEDIA_TYPE_NB;
    return true;
}

bool ffplay_reader_setup_opts(uint64_t job, uint64_t *code)
{
    FFplayReader *r = ffplay_reader(job);
    int err = setup_find_stream_info_opts(r->ic, codec_opts, &r->opts);
    if (err < 0)
        av_log(NULL, AV_LOG_ERROR, "Error setting up avformat_find_stream_info() options\n");
    *code = err;
    return true;
}

bool ffplay_reader_find_info(uint64_t job, uint64_t *code)
{
    FFplayReader *r = ffplay_reader(job);
    *code = avformat_find_stream_info(r->ic, r->opts);
    return true;
}

bool ffplay_reader_free_option(uint64_t job, uint64_t index)
{
    av_dict_free(&ffplay_reader(job)->opts[index]);
    return true;
}

bool ffplay_reader_free_options(uint64_t job)
{
    av_freep(&ffplay_reader(job)->opts);
    return true;
}

bool ffplay_reader_probe_warning(uint64_t job)
{
    av_log(NULL, AV_LOG_WARNING, "%s: could not find codec parameters\n", ffplay_reader(job)->is->filename);
    return true;
}

bool ffplay_reader_timing(uint64_t job, uint64_t *automatic, uint64_t *forbidden, uint64_t *discontinuous)
{
    AVFormatContext *ic = ffplay_reader(job)->ic;
    if (ic->pb)
        ic->pb->eof_reached = 0;
    *automatic = seek_by_bytes < 0;
    *forbidden = !!(ic->iformat->flags & AVFMT_NO_BYTE_SEEK);
    *discontinuous = !!(ic->iformat->flags & AVFMT_TS_DISCONT);
    return true;
}

bool ffplay_reader_ogg_input(uint64_t job)
{
    return !strcmp("ogg", ffplay_reader(job)->ic->iformat->name);
}

bool ffplay_reader_byte_seek(uint64_t enabled)
{
    seek_by_bytes = enabled;
    return true;
}

bool ffplay_reader_duration_limit(uint64_t job, uint64_t seconds)
{
    ffplay_reader(job)->is->max_frame_duration = seconds;
    return true;
}

bool ffplay_reader_presentation(uint64_t job)
{
    FFplayReader *r = ffplay_reader(job);
    int result;
    FFplayStartInput startup = { .is = r->is, .ic = r->ic, .result = &result };
    return vive_play_read_presentation((uintptr_t)&startup);
}

bool ffplay_reader_inspect_stream(uint64_t job, uint64_t index, uint64_t *kind)
{
    AVStream *st = ffplay_reader(job)->ic->streams[index];
    *kind = st->codecpar->codec_type;
    st->discard = AVDISCARD_ALL;
    return true;
}

bool ffplay_reader_selected(uint64_t job, uint64_t kind, uint64_t *index)
{
    *index = ffplay_reader(job)->selected[kind];
    return true;
}

bool ffplay_reader_specified(uint64_t kind)
{
    return wanted_stream_spec[kind] != NULL;
}

bool ffplay_reader_matches(uint64_t job, uint64_t index, uint64_t kind)
{
    AVFormatContext *ic = ffplay_reader(job)->ic;
    return avformat_match_stream_specifier(ic, ic->streams[index], wanted_stream_spec[kind]) > 0;
}

bool ffplay_reader_select_stream(uint64_t job, uint64_t kind, uint64_t index)
{
    ffplay_reader(job)->selected[kind] = (int)index;
    return true;
}

bool ffplay_reader_clear_update(uint64_t job, uint64_t index)
{
    ffplay_reader(job)->ic->streams[index]->event_flags &= ~AVSTREAM_EVENT_FLAG_METADATA_UPDATED;
    return true;
}

bool ffplay_reader_unknown_specifier(uint64_t kind)
{
    av_log(NULL, AV_LOG_ERROR, "Stream specifier %s does not match any %s stream\n",
           wanted_stream_spec[kind], av_get_media_type_string(kind));
    return true;
}

bool ffplay_reader_disabled_tracks(uint64_t *video, uint64_t *audio, uint64_t *subtitles)
{
    *video = video_disable;
    *audio = audio_disable;
    *subtitles = subtitle_disable;
    return true;
}

bool ffplay_reader_best(uint64_t job, uint64_t kind, uint64_t wanted, uint64_t related, uint64_t *index)
{
    *index = av_find_best_stream(ffplay_reader(job)->ic, kind, (int)wanted, (int)related, NULL, 0);
    return true;
}

bool ffplay_reader_display_mode(uint64_t job)
{
    ffplay_reader(job)->is->show_mode = show_mode;
    return true;
}

bool ffplay_reader_display_size(uint64_t job, uint64_t index, uint64_t *width, uint64_t *height,
                               uint64_t *num, uint64_t *den)
{
    AVFormatContext *ic = ffplay_reader(job)->ic;
    AVStream *st = ic->streams[index];
    AVRational sar = av_guess_sample_aspect_ratio(ic, st, NULL);
    *width = st->codecpar->width;
    *height = st->codecpar->height;
    *num = sar.num;
    *den = sar.den;
    return true;
}

bool ffplay_reader_set_size(uint64_t width, uint64_t height, uint64_t num, uint64_t den)
{
    set_default_window_size((int)width, (int)height, (AVRational){ (int)num, (int)den });
    return true;
}

bool ffplay_reader_component(uint64_t job, uint64_t index, uint64_t *code)
{
    *code = stream_component_open(ffplay_reader(job)->is, (int)index);
    return true;
}

bool ffplay_reader_automatic_mode(uint64_t job)
{
    return ffplay_reader(job)->is->show_mode == SHOW_MODE_NONE;
}

bool ffplay_reader_set_mode(uint64_t job, uint64_t mode)
{
    ffplay_reader(job)->is->show_mode = mode;
    return true;
}

bool ffplay_reader_open_tracks(uint64_t job, uint64_t *video, uint64_t *audio)
{
    VideoState *is = ffplay_reader(job)->is;
    *video = is->video_stream;
    *audio = is->audio_stream;
    return true;
}

bool ffplay_reader_no_tracks(uint64_t job)
{
    av_log(NULL, AV_LOG_FATAL, "Failed to open file '%s' or configure filtergraph\n",
           ffplay_reader(job)->is->filename);
    return true;
}

bool ffplay_reader_buffer_policy(uint64_t job)
{
    uint64_t result;
    if (!vive_play_start_buffer((uint32_t)infinite_buffer, ffplay_reader(job)->is->realtime, &result))
        return false;
    infinite_buffer = (int32_t)result;
    return true;
}
