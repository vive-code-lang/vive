/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Keep FFmpeg's actual buffer reference counting and internal-frame destructor. */
static const char *fault;
static int target_call, fault_calls, events;
static unsigned memories, semaphores, mappings, arrays;
static int check_offsets, bad_offsets;
static AVBufferRef *cuda_source_ref, *cuda_cache_ref, *destination_ref;

static int event(const char *name)
{
    printf(" %s", name);
    events++;
    return fault && !strcmp(name, fault) && ++fault_calls == target_call;
}
static int trace_close(int fd)
{
    event("close");
    printf("(%d)", fd);
    return 0;
}
static AVBufferRef *trace_ref(const AVBufferRef *ref)
{
    int fail = event("cache-ref");
    printf("(%d,%d)", ref == cuda_source_ref, av_buffer_get_ref_count(ref));
    if (fail) return NULL;
    cuda_cache_ref = av_buffer_ref(ref);
    return cuda_cache_ref;
}
static void trace_unref(AVBufferRef **ref)
{
    event("unref");
    printf("(%d,%d)", *ref == cuda_cache_ref ? 1 : *ref == destination_ref ? 2 : 0,
           *ref ? av_buffer_get_ref_count(*ref) : 0);
    av_buffer_unref(ref);
}
static int trace_mutex_destroy(pthread_mutex_t *mutex)
{
    event("mutex-destroy");
    return pthread_mutex_destroy(mutex);
}
static void trace_freep(void *pointer)
{
    event("free-internal");
    printf("(%d)", !!*(void **)pointer);
    av_freep(pointer);
}
static int trace_prepare(AVHWFramesContext *fc, FFVkExecPool *pool, AVVkFrame *frame, int mode)
{
    int fail = event("prepare");
    printf("(%d,%zu)", mode, (size_t)frame->img[0]);
    return fail ? AVERROR(EBUSY) : 0;
}
#ifdef _WIN32
static int win8;
static BOOL trace_close_handle(HANDLE h)
{
    event("close-handle");
    printf("(%zu)", (size_t)h);
    return TRUE;
}
static BOOL trace_version(void) { return win8; }
#define CloseHandle trace_close_handle
#define IsWindows8OrGreater trace_version
#endif
#define close trace_close
#define av_buffer_ref trace_ref
#define av_buffer_unref trace_unref
#define pthread_mutex_destroy trace_mutex_destroy
#define av_freep trace_freep
