/* Test-only observer. Both players receive the same SDL queue after their
 * real video window and selected streams have opened. */
static VideoState *script_state;
static SDL_Thread *script_thread(SDL_ThreadFunction fn,const char *name,void *arg) {
    if (!strcmp(name,"read_thread")) script_state=arg;
    return SDL_CreateThread(fn,name,arg);
}
#undef SDL_CreateThread
#define SDL_CreateThread(fn,name,arg) script_thread(fn,name,arg)

static int script_peep(SDL_Event *events,int n,SDL_eventaction action,Uint32 low,Uint32 high) {
    static const char *cursor;
    static char previous[40]="start";
    VideoState *is=script_state;
    if (action!=SDL_GETEVENT || !is || !is->width || !is->ic || !is->video_st || !is->audio_st)
        return SDL_PeepEvents(events,n,action,low,high);
    if (!cursor) cursor=getenv("VIVE_EVENT_SCRIPT");
    if (!cursor || !*cursor) return SDL_PeepEvents(events,n,action,low,high);
    FILE *log=fopen(getenv("VIVE_EVENT_TRACE"),"a");
    if (!log) abort();
    fprintf(log,"%s %d %d %d %d %d %d %d %d %d %d %d %d\n",previous,
            is->paused,is->step,is->muted,is->audio_volume,is_full_screen,is->show_mode,
            is->vfilter_idx,is->width,is->height,is->video_stream,is->audio_stream,is->subtitle_stream);
    fclose(log);

    const char *end=strchr(cursor,',');
    size_t len=end?(size_t)(end-cursor):strlen(cursor);
    if (!len || len>=sizeof(previous)) abort();
    memcpy(previous,cursor,len); previous[len]=0; cursor+=len+(end!=NULL);
    SDL_Event event={0};
    if (!strcmp(previous,"left-click") || !strcmp(previous,"right-click")) {
        event.type=SDL_MOUSEBUTTONDOWN; event.button.button=previous[0]=='l'?SDL_BUTTON_LEFT:SDL_BUTTON_RIGHT;
        event.button.x=is->width/2;
    } else if (!strcmp(previous,"move") || !strcmp(previous,"drag")) {
        event.type=SDL_MOUSEMOTION; event.motion.state=previous[0]=='d'?SDL_BUTTON_RMASK:0;
        event.motion.x=is->width/3;
    } else if (!strcmp(previous,"resize") || !strcmp(previous,"expose")) {
        event.type=SDL_WINDOWEVENT; event.window.event=previous[0]=='r'?SDL_WINDOWEVENT_SIZE_CHANGED:SDL_WINDOWEVENT_EXPOSED;
        event.window.data1=47; event.window.data2=33;
    } else if (!strcmp(previous,"close")) {
        event.type=SDL_QUIT;
    } else if (!strcmp(previous,"reader-quit")) {
        event.type=FF_QUIT_EVENT;
    } else {
        event.type=SDL_KEYDOWN;
        event.key.keysym.sym=SDL_GetKeyFromName(previous);
        if (event.key.keysym.sym==SDLK_UNKNOWN) abort();
    }
    SDL_FlushEvents(SDL_FIRSTEVENT,SDL_LASTEVENT);
    if (SDL_PushEvent(&event)!=1) abort();
    return SDL_PeepEvents(events,n,action,low,high);
}
#define SDL_PeepEvents(events,n,action,lo,hi) script_peep(events,n,action,lo,hi)
