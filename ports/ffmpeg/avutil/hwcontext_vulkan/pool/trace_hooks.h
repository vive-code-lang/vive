/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
static const char *fault;
static int nth, reached, events;
static VulkanFramesPriv *active;
static unsigned images, sems, allocations;
static int refuse_formats, bad_modifier, unavailable_memory;
static int event(const char *name)
{
    printf(" %s", name); events++;
    return fault && !strcmp(name, fault) && ++reached == nth;
}
static int exec_id(const FFVkExecPool *pool)
{
    return pool == &active->compute_exec ? 1 : pool == &active->upload_exec ? 2 : 3;
}
static int trace_pool_init(FFVulkanContext *s, AVVulkanDeviceQueueFamily *q, FFVkExecPool *pool,
                           int n, int queries, VkQueryType type, int wide, const void *chain)
{
    int fail = event("exec-init");
    printf("(%d,%d,%d,%d,%d,%d,%d,%d)", exec_id(pool), q->idx, q->num, n, queries, type, wide, !!chain);
    return fail ? AVERROR(EIO) : 0;
}
static void trace_pool_free(FFVulkanContext *s, FFVkExecPool *pool)
{
    event("exec-free"); printf("(%d)", exec_id(pool));
}
static int trace_prepare(AVHWFramesContext *fc, FFVkExecPool *pool, AVVkFrame *frame, int mode)
{
    int fail = event("prepare");
    printf("(%d,%d,%zu)", exec_id(pool), mode, (size_t)frame->img[0]);
    return fail ? AVERROR(EBUSY) : 0;
}
static AVVkFrame *trace_frame_alloc(void)
{
    return event("frame-alloc") ? NULL : av_vk_frame_alloc();
}
static void *trace_calloc(size_t n, size_t size)
{
    int fail = event("calloc"); printf("(%zu,%zu)", n, size);
    return fail ? NULL : av_calloc(n, size);
}
static AVBufferPool *trace_buffer_pool(size_t size, void *opaque,
                                      AVBufferRef *(*alloc)(void *, size_t), void (*release)(void *))
{
    int fail = event("buffer-pool"); printf("(%zu,%d,%d)", size, !!alloc, !!release);
    return fail ? NULL : av_buffer_pool_init2(size, opaque, alloc, release);
}
static AVBufferRef *trace_buffer_create(uint8_t *data, size_t size, void (*release)(void *, uint8_t *),
                                        void *opaque, int flags)
{
    int fail = event("buffer-wrap"); printf("(%zu,%d,%d)", size, !!release, flags);
    return fail ? NULL : av_buffer_create(data, size, release, opaque, flags);
}
static AVBufferRef *trace_pool_get(AVBufferPool *pool)
{
    return event("buffer-get") ? NULL : av_buffer_pool_get(pool);
}
static void trace_pool_uninit(AVBufferPool **pool)
{
    event("temp-uninit"); printf("(%d)", !!*pool); av_buffer_pool_uninit(pool);
}
#ifdef _WIN32
static int win8;
static BOOL trace_version(void) { return win8; }
#define IsWindows8OrGreater trace_version
#endif
#define ff_vk_exec_pool_init trace_pool_init
#define ff_vk_exec_pool_free trace_pool_free
#define av_vk_frame_alloc trace_frame_alloc
#define av_calloc trace_calloc
#define av_buffer_pool_init2 trace_buffer_pool
#define av_buffer_create trace_buffer_create
#define av_buffer_pool_get trace_pool_get
#define av_buffer_pool_uninit trace_pool_uninit
