/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Inserted after FFmpeg's internal types, immediately before the interop routines. */
static AVVkFrame trace_vkframe;
static AVDRMFrameDescriptor trace_descriptor;
static AVDRMFrameDescriptor trace_input;
static AVFrame trace_tmp;
static FFVkExecContext trace_exec;
static AVHWFramesContext *trace_frames;
static HWMapDescriptor trace_map;
static const char *trace_fail;
static int trace_nth, trace_seen, trace_images, trace_sems, trace_memory;
static int trace_calls;

static int event(const char *name)
{
    printf(" %s", name);
    trace_calls++;
    return trace_fail && !strcmp(name, trace_fail) && ++trace_seen == trace_nth;
}

static AVVkFrame *trace_alloc_vk(void)
{
    return event("vk-frame-alloc") ? NULL : &trace_vkframe;
}
static void trace_free_vk(AVHWFramesContext *fc, AVVkFrame *f)
{
    event("vk-frame-free");
    /* FFmpeg 8.1.1 uses a different context for map-create failure. */
    printf("(%d,%d)", fc == trace_frames, !!f);
}
static void *trace_mallocz(size_t size)
{
    printf("(%zu)", size);
    return event("descriptor-alloc") ? NULL : &trace_descriptor;
}
static void trace_free(void *p)
{
    event("descriptor-free");
    printf("(%d)", p == &trace_descriptor);
}
static int trace_dup(int fd)
{
    event("dup");
    printf("(%d)", fd);
    return fd + 100;
}
static int trace_close(int fd)
{
    event("close");
    printf("(%d)", fd);
    return 0;
}
static int trace_ioctl(int fd, unsigned long request, struct dma_buf_export_sync_file *file)
{
    int fail = event("sync-file");
    printf("(%d,%d,%u,%d)", fd, request == DMA_BUF_IOCTL_EXPORT_SYNC_FILE, file->flags, file->fd);
    if (fail) {
        errno = EIO;
        return -1;
    }
    file->fd = fd + 200;
    return 0;
}
static int trace_alloc_mem(AVHWDeviceContext *ctx, VkMemoryRequirements *req,
                           VkMemoryPropertyFlagBits want, const void *chain,
                           VkMemoryPropertyFlagBits *flags, VkDeviceMemory *mem)
{
    const VkBaseInStructure *h = chain;
    const VkMemoryDedicatedAllocateInfo *ded = h->sType == VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO ? chain : NULL;
    const VkImportMemoryFdInfoKHR *import = ded ? ded->pNext : chain;
    int fail = event("alloc-memory");
    printf("(%"PRIu64",%"PRIu64",%u,%u,%zu,%u,%d)", req->size, req->alignment,
           req->memoryTypeBits, want, (size_t)(ded ? ded->image : 0), import->handleType, import->fd);
    if (fail) return AVERROR(ENOMEM);
    *flags |= want;
    *mem = (VkDeviceMemory)(uintptr_t)(500 + ++trace_memory);
    return 0;
}
static int trace_prepare(AVHWFramesContext *fc, FFVkExecPool *pool, AVVkFrame *f, enum PrepMode mode)
{
    int fail = event("prepare");
    printf("(%d,%zu)", mode, (size_t)f->img[0]);
    return fail ? AVERROR(EBUSY) : 0;
}
static int trace_create_map(AVBufferRef *ref, AVFrame *dst, const AVFrame *src,
                            void (*unmap)(AVHWFramesContext *, HWMapDescriptor *), void *p)
{
    int fail = event("map-create");
    printf("(%d,%d,%d)", dst->format, src->format, dst->data[0] == (uint8_t *)p);
    if (fail) return AVERROR(ENFILE);
    trace_map = (HWMapDescriptor){ .source = (AVFrame *)src, .priv = p, .unmap = unmap };
    return 0;
}
static AVFrame *trace_alloc_tmp(void)
{
    return event("tmp-alloc") ? NULL : &trace_tmp;
}
static void trace_free_tmp(AVFrame **f)
{
    event("tmp-free");
    printf("(%d)", *f == &trace_tmp);
    *f = NULL;
}
static int trace_hw_map(AVFrame *dst, const AVFrame *src, int flags)
{
    int fail = event("va-map");
    printf("(%d,%d,%d)", dst->format, src->format, flags);
    if (fail) return AVERROR(EACCES);
    if (dst->format == AV_PIX_FMT_DRM_PRIME) {
        dst->data[0] = (uint8_t *)&trace_input;
        dst->width = src->width;
        dst->height = src->height;
    }
    return 0;
}
static int trace_replace(AVFrame *dst, const AVFrame *src)
{
    int fail = event("map-replace");
    printf("(%d,%d)", dst->format, src->format);
    return fail ? AVERROR(ERANGE) : 0;
}
static VAStatus trace_va_sync(VADisplay display, VASurfaceID id)
{
    int fail = event("va-sync");
    printf("(%zu,%u)", (size_t)display, id);
    return fail ? VA_STATUS_ERROR_OPERATION_FAILED : VA_STATUS_SUCCESS;
}
static FFVkExecContext *trace_get(FFVulkanContext *s, FFVkExecPool *p)
{
    event("exec-get");
    return &trace_exec;
}
static int trace_start(FFVulkanContext *s, FFVkExecContext *e)
{
    event("exec-start");
    return 0;
}
static int trace_add_sem(FFVulkanContext *s, FFVkExecContext *e, VkSemaphore *sem,
                         int n, VkPipelineStageFlagBits2 stage, int wait)
{
    int fail = event("dep-sems");
    printf("(%d,%"PRIu64",%d", n, (uint64_t)stage, wait);
    for (int i = 0; i < n; i++) printf(",%zu", (size_t)sem[i]);
    printf(")");
    return fail ? AVERROR(ENOBUFS) : 0;
}
static int trace_add_frame(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f,
                           VkPipelineStageFlagBits2 wait, VkPipelineStageFlagBits2 signal)
{
    int fail = event("dep-frame");
    printf("(%d,%"PRIu64",%"PRIu64")", f->format, (uint64_t)wait, (uint64_t)signal);
    return fail ? AVERROR(EAGAIN) : 0;
}
static void trace_barrier(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f,
                          VkImageMemoryBarrier2 *bar, int *n, VkPipelineStageFlags2 src,
                          VkPipelineStageFlags2 dst, VkAccessFlagBits2 access, VkImageLayout layout, uint32_t qf)
{
    event("frame-barrier");
    printf("(%"PRIu64",%"PRIu64",%"PRIu64",%u,%u)", src, dst, (uint64_t)access, layout, qf);
    bar[0] = (VkImageMemoryBarrier2){ .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .dstQueueFamilyIndex = qf };
    *n = 1;
}
static int trace_submit(FFVulkanContext *s, FFVkExecContext *e)
{
    return event("exec-submit") ? AVERROR(ENOSPC) : 0;
}
#define av_vk_frame_alloc trace_alloc_vk
#define vulkan_frame_free trace_free_vk
#define av_mallocz trace_mallocz
#define av_free trace_free
#define dup trace_dup
#define close trace_close
#define ioctl trace_ioctl
#define alloc_mem trace_alloc_mem
#define prepare_frame trace_prepare
#define ff_hwframe_map_create trace_create_map
#define av_frame_alloc trace_alloc_tmp
#define av_frame_free trace_free_tmp
#define av_hwframe_map trace_hw_map
#define ff_hwframe_map_replace trace_replace
#define vaSyncSurface trace_va_sync
#define ff_vk_exec_get trace_get
#define ff_vk_exec_start trace_start
#define ff_vk_exec_add_dep_bool_sem trace_add_sem
#define ff_vk_exec_add_dep_frame trace_add_frame
#define ff_vk_frame_barrier trace_barrier
#define ff_vk_exec_submit trace_submit
