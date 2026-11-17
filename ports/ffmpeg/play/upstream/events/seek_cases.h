/* Exercise the player's actual keyboard/mouse loop and its wakeable demux request. */
static char seek_log[512];
static void log_seek(void *ctx, int level, const char *fmt, va_list args)
{
    size_t used = strlen(seek_log);
    if (level <= AV_LOG_VERBOSE) vsnprintf(seek_log + used, sizeof(seek_log) - used, fmt, args);
}

static int64_t seek_file_size(void *size, int64_t offset, int whence)
{
    return whence == AVSEEK_SIZE ? *(int64_t *)size : AVERROR(ENOSYS);
}

static int check_seeks(void)
{
    static VideoState state;
    const double clocks[] = {NAN, -1.75, 0, 0.099999, 0.1, 1.2345678, 2, 3580.123, 76543.123456};
    const float intervals[] = {0, 0.0625f, -1.125f, 123.45f};
    const int32_t xs[] = {-83, -1, 0, 1, 77, 349, 1280, 1500};
    const int64_t durations[] = {AV_NOPTS_VALUE, -125, 0, 501337, 6871234567, (INT64_C(2147483648)+12345)*1000000};
    const int64_t starts[] = {AV_NOPTS_VALUE, -4000123, 3250000};
    const int64_t rates[] = {0, 725000, 8189, 4000000123};
    const SDL_Keycode keys[] = {SDLK_LEFT, SDLK_RIGHT, SDLK_UP, SDLK_DOWN, SDLK_PAGEUP, SDLK_PAGEDOWN};
    AVChapter chapters[] = {{.start=-350,.time_base={1,1000}}, {.start=10,.time_base={1,100}},
                            {.start=15,.time_base={2,15}}, {.start=90,.time_base={1,12}}};
    AVChapter *table[] = {chapters, chapters+1, chapters+2, chapters+3};
    int64_t file_bytes;
    AVFormatContext ic = {.chapters=table};
    ic.pb = avio_alloc_context(av_malloc(4096), 4096, 0, &file_bytes, NULL, NULL, seek_file_size);
    state.continue_read_thread = SDL_CreateCond();
    if (!ic.pb || !state.continue_read_thread) return 0;
    state.ic = &ic;
    state.width = 1280;
    state.av_sync_type = AV_SYNC_EXTERNAL_CLOCK;
    state.extclk.queue_serial = &state.extclk.serial;
    state.extclk.paused = 1;
    state.pictq.pktq = &state.videoq;
    state.sampq.pktq = &state.audioq;
    av_log_set_callback(log_seek);

    for (int config=0; config<4; ++config) {
        file_bytes = config==2 ? -1 : config==3 ? INT64_C(4000000000123) : 978341;
        ic.nb_chapters = config==0 ? 0 : config==1 ? 1 : 4;
        ic.bit_rate = rates[config];
        state.video_stream = config%3==1 ? -1 : 3;
        state.audio_stream = config==3 ? -1 : 4;
        state.pictq.rindex_shown = !(config & 1);
        state.sampq.rindex_shown = !!(config & 2);
        state.pictq.queue[0].pos = config==2 ? -9 : 123123;
        state.sampq.queue[0].pos = config==3 ? -7 : 987654;
        for (unsigned c=0; c<FF_ARRAY_ELEMS(clocks); ++c)
        for (int mode=0; mode<2; ++mode)
        for (int pending=0; pending<2; ++pending)
        for (unsigned epoch=0; epoch<FF_ARRAY_ELEMS(starts); ++epoch)
        for (int action=0; action<17; ++action) {
            ic.duration = durations[c % FF_ARRAY_ELEMS(durations)];
            ic.start_time = starts[epoch];
            ic.pb->pos = 7654321;
            state.extclk.pts = clocks[c];
            state.seek_pos = 479999;
            state.seek_rel = -80;
            state.seek_flags = c & 1 ? 7 : 0x11;
            state.seek_req = pending;
            seek_by_bytes = mode;
            seek_interval = intervals[(c+config) % FF_ARRAY_ELEMS(intervals)];
            seek_wakes = 0;
            seek_log[0] = 0;
            if (action < 8) {
                SDL_Event ev = {.type=SDL_MOUSEBUTTONDOWN};
                ev.button.button = SDL_BUTTON_RIGHT;
                ev.button.x = xs[action];
                if (!send_event(&state,ev)) return 0;
            } else if (action < 14) {
                if (!press_key(&state,keys[action-8])) return 0;
            } else {
                stream_seek(&state, INT64_C(987654321000)*(action-14), -INT64_C(123456)*(action-14), mode);
            }
            seek_log[strcspn(seek_log,"\n")] = 0;
            printf("seek %d %u %d %d %u %d %"PRId64" %"PRId64" %d %d %d %s\n",config,c,mode,pending,epoch,
                   action,state.seek_pos,state.seek_rel,state.seek_flags,state.seek_req,seek_wakes,seek_log);
        }
    }
    SDL_DestroyCond(state.continue_read_thread);
    av_freep(&ic.pb->buffer);
    avio_context_free(&ic.pb);
    return 1;
}
