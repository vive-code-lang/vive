/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
bool ffplay_session_new_state(uint64_t *state)
{
    *state = (uintptr_t)av_mallocz(sizeof(VideoState));
    return true;
}

bool ffplay_session_initialize_streams(uint64_t state)
{
    VideoState *s = session_state(state);
    s->last_video_stream = s->video_stream = -1;
    s->last_audio_stream = s->audio_stream = -1;
    s->last_subtitle_stream = s->subtitle_stream = -1;
    return true;
}

bool ffplay_session_copy_filename(uint64_t state, uint64_t filename)
{
    VideoState *s = session_state(state);
    s->filename = av_strdup((const char *)(uintptr_t)filename);
    return s->filename != NULL;
}

bool ffplay_session_source_format(uint64_t state, uint64_t format)
{
    session_state(state)->iformat = (const AVInputFormat *)(uintptr_t)format;
    return true;
}

bool ffplay_session_init_frames(uint64_t state, uint64_t kind)
{
    SessionTrack t = session_track(state, kind);
    return frame_queue_init(t.frames, t.packets, t.capacity, t.keep) >= 0;
}

bool ffplay_session_init_packets(uint64_t state, uint64_t kind)
{
    return packet_queue_init(session_track(state, kind).packets) >= 0;
}

bool ffplay_session_init_condition(uint64_t state)
{
    VideoState *s = session_state(state);
    s->continue_read_thread = SDL_CreateCond();
    if (!s->continue_read_thread)
        av_log(NULL, AV_LOG_FATAL, "SDL_CreateCond(): %s\n", SDL_GetError());
    return s->continue_read_thread != NULL;
}

bool ffplay_session_init_clocks(uint64_t state)
{
    VideoState *s = session_state(state);
    init_clock(&s->vidclk, &s->videoq.serial);
    init_clock(&s->audclk, &s->audioq.serial);
    init_clock(&s->extclk, &s->extclk.serial);
    s->audio_clock_serial = -1;
    return true;
}

bool ffplay_session_startup_volume(uint64_t *value, uint64_t *limit)
{
    *value = (int64_t)startup_volume;
    *limit = SDL_MIX_MAXVOLUME;
    return true;
}

bool ffplay_session_warn_volume(uint64_t value, uint64_t direction)
{
    av_log(NULL, AV_LOG_WARNING,
           direction == 1 ? "-volume=%d < 0, setting to 0\n" : "-volume=%d > 100, setting to 100\n",
           (int)value);
    return true;
}

bool ffplay_session_background_none(uint64_t state)
{
    session_state(state)->render_params.video_background_type = VIDEO_BACKGROUND_NONE;
    return true;
}

bool ffplay_session_parse_color(uint64_t state)
{
    VideoState *s = session_state(state);
    if (av_parse_color(s->render_params.video_background_color, video_background, -1, NULL) < 0)
        return false;
    s->render_params.video_background_type = VIDEO_BACKGROUND_COLOR;
    return true;
}

bool ffplay_session_set_playback(uint64_t state, uint64_t volume)
{
    VideoState *s = session_state(state);
    startup_volume = (int)volume;
    s->audio_volume = startup_volume; s->muted = 0; s->av_sync_type = av_sync_type;
    return true;
}

bool ffplay_session_start_reader(uint64_t state)
{
    VideoState *s = session_state(state);
    s->read_tid = SDL_CreateThread(read_thread, "read_thread", s);
    if (!s->read_tid)
        av_log(NULL, AV_LOG_FATAL, "SDL_CreateThread(): %s\n", SDL_GetError());
    return s->read_tid != NULL;
}

static VideoState *stream_open(const char *filename, const AVInputFormat *iformat)
{
    uint64_t address;
    av_assert0(vive_play_session_open((uintptr_t)filename, (uintptr_t)iformat, video_background != NULL,
                                     (const uint8_t *)video_background, video_background ? strlen(video_background) : 0,
                                     &address));
    return (VideoState *)(uintptr_t)address;
}
