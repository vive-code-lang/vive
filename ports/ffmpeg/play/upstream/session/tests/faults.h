/* Test observer included in both real ffplay translation units. It denies
 * named calls only on the main thread while stream_open owns the new state. */
static SDL_threadID observed_main;
static int opening, occurrence;
static void *owned_state, *owned_name;

static void observe_session(const char *event, int value)
{
    const char *log = getenv("VIVE_SESSION_TRACE");
    if (!observed_main || SDL_ThreadID() != observed_main || !log) return;
    FILE *out = fopen(log, "a");
    if (!out) abort();
    fprintf(out, "%s %d\n", event, value);
    fclose(out);
}

static int deny(const char *call)
{
    const char *which = getenv("VIVE_SESSION_DENY");
    if (!opening || SDL_ThreadID() != observed_main || !which) return 0;
    size_t n = strlen(call);
    if (strncmp(which, call, n) || which[n] != ':') return 0;
    if (++occurrence != atoi(which+n+1)) return 0;
    observe_session(call, occurrence);
    return 1;
}

static void *observed_mallocz(size_t bytes)
{
    if (deny("state")) return NULL;
    void *p = av_mallocz(bytes);
    if (opening && SDL_ThreadID() == observed_main && bytes == sizeof(VideoState)) {
        owned_state = p; if (p) observe_session("new-state", 1);
    }
    return p;
}

static char *observed_strdup(const char *value)
{
    if (deny("filename")) return NULL;
    char *p = av_strdup(value);
    if (opening && SDL_ThreadID() == observed_main) {
        owned_name = p; if (p) observe_session("new-name", 1);
    }
    return p;
}

static void observed_free(void *ptr)
{
    if (ptr && ptr == owned_name) { observe_session("free-name", 1); owned_name = NULL; }
    if (ptr && ptr == owned_state) { observe_session("free-state", 1); owned_state = NULL; }
    av_free(ptr);
}

static AVFrame *observed_frame(void)
{
    AVFrame *f = deny("frame") ? NULL : av_frame_alloc();
    if (f && opening) observe_session("new-frame", 1);
    return f;
}
static void observed_frame_free(AVFrame **frame)
{
    if (*frame) observe_session("free-frame", 1);
    av_frame_free(frame);
}
static SDL_mutex *observed_mutex(void)
{
    SDL_mutex *m = deny("mutex") ? NULL : SDL_CreateMutex();
    if (m && opening) observe_session("new-mutex", 1);
    return m;
}
static SDL_cond *observed_cond(void)
{
    SDL_cond *c = deny("cond") ? NULL : SDL_CreateCond();
    if (c && opening) observe_session("new-cond", 1);
    return c;
}
static AVFifo *observed_fifo(size_t count, size_t size, unsigned flags)
{
    AVFifo *fifo = deny("fifo") ? NULL : av_fifo_alloc2(count, size, flags);
    if (fifo && opening) observe_session("new-fifo", 1);
    return fifo;
}
static void observed_fifo_free(AVFifo **fifo)
{
    if (*fifo) observe_session("free-fifo", 1);
    av_fifo_freep2(fifo);
}
static SDL_Thread *observed_thread(SDL_ThreadFunction fn, const char *name, void *arg)
{
    return !strcmp(name, "read_thread") && deny("thread") ? NULL : SDL_CreateThread(fn, name, arg);
}
static void observed_wait(SDL_Thread *thread, int *code)
{
    observe_session("wait", thread != NULL);
    SDL_WaitThread(thread, code);
}
static void observed_format_close(AVFormatContext **ic)
{
    observe_session("close-input", *ic != NULL);
    avformat_close_input(ic);
}
static void observed_destroy_mutex(SDL_mutex *m)
{
    observe_session("destroy-mutex", m != NULL);
    SDL_DestroyMutex(m);
}
static void observed_destroy_cond(SDL_cond *c)
{
    observe_session("destroy-cond", c != NULL);
    SDL_DestroyCond(c);
}

#define av_mallocz(bytes) observed_mallocz(bytes)
#define av_strdup(value) observed_strdup(value)
#define av_free(ptr) observed_free(ptr)
#define av_frame_alloc() observed_frame()
#define av_frame_free(frame) observed_frame_free(frame)
#define av_fifo_freep2(fifo) observed_fifo_free(fifo)
#define av_fifo_alloc2(count, size, flags) observed_fifo(count, size, flags)
#define SDL_CreateMutex() observed_mutex()
#define SDL_CreateCond() observed_cond()
#undef SDL_CreateThread
#define SDL_CreateThread(fn, name, arg) observed_thread(fn, name, arg)
#define SDL_WaitThread(thread, code) observed_wait(thread, code)
#define avformat_close_input(ic) observed_format_close(ic)
#define SDL_DestroyMutex(m) observed_destroy_mutex(m)
#define SDL_DestroyCond(c) observed_destroy_cond(c)
