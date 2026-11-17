/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <inttypes.h>
#include "trace_provider.c"

#define HANDLE(T, value) ((T)(uintptr_t)(value))
#define REJECT ((CUresult)1)

static CUresult CUDAAPI error_text(CUresult e, const char **str)
{
    *str = "injected";
    return CUDA_SUCCESS;
}
static CUresult CUDAAPI push(CUcontext context)
{
    int fail = event("push");
    printf("(%zu)", (size_t)context);
    return fail ? REJECT : CUDA_SUCCESS;
}
static CUresult CUDAAPI pop(CUcontext *context)
{
    int fail = event("pop");
    *context = HANDLE(CUcontext, 13);
    return fail ? REJECT : CUDA_SUCCESS;
}
static VkResult VKAPI_CALL mem_fd(VkDevice d, const VkMemoryGetFdInfoKHR *i, int *fd)
{
    int fail = event("mem-fd");
    printf("(%d,%zu,%u)", i->sType == VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR,
           (size_t)i->memory, i->handleType);
    *fd = (size_t)i->memory + 10;
    return fail ? VK_ERROR_TOO_MANY_OBJECTS : VK_SUCCESS;
}
static VkResult VKAPI_CALL sem_fd(VkDevice d, const VkSemaphoreGetFdInfoKHR *i, int *fd)
{
    int fail = event("sem-fd");
    printf("(%d,%zu,%u)", i->sType == VK_STRUCTURE_TYPE_SEMAPHORE_GET_FD_INFO_KHR,
           (size_t)i->semaphore, i->handleType);
    *fd = (size_t)i->semaphore + 20;
    return fail ? VK_ERROR_TOO_MANY_OBJECTS : VK_SUCCESS;
}
#ifdef _WIN32
static VkResult VKAPI_CALL mem_win(VkDevice d, const VkMemoryGetWin32HandleInfoKHR *i, HANDLE *h)
{
    int fail = event("mem-fd");
    printf("(%d,%zu,%u)", i->sType == VK_STRUCTURE_TYPE_MEMORY_GET_WIN32_HANDLE_INFO_KHR, (size_t)i->memory, i->handleType);
    *h = HANDLE(HANDLE, UINT64_C(0x100000000) + (size_t)i->memory + 10);
    return fail ? VK_ERROR_TOO_MANY_OBJECTS : VK_SUCCESS;
}
static VkResult VKAPI_CALL sem_win(VkDevice d, const VkSemaphoreGetWin32HandleInfoKHR *i, HANDLE *h)
{
    int fail = event("sem-fd");
    printf("(%d,%zu,%u)", i->sType == VK_STRUCTURE_TYPE_SEMAPHORE_GET_WIN32_HANDLE_INFO_KHR, (size_t)i->semaphore, i->handleType);
    *h = HANDLE(HANDLE, UINT64_C(0x200000000) + (size_t)i->semaphore + 20);
    return fail ? VK_ERROR_TOO_MANY_OBJECTS : VK_SUCCESS;
}
#define EXTERNAL_HANDLE(d) ((uintptr_t)(d)->handle.win32.handle)
#else
#define EXTERNAL_HANDLE(d) ((uintptr_t)(d)->handle.fd)
#endif

static CUresult CUDAAPI import_memory(CUexternalMemory *out, const CUDA_EXTERNAL_MEMORY_HANDLE_DESC *d)
{
    int fail = event("import-mem");
    printf("(%u,%zu,%llu,%u)", d->type, EXTERNAL_HANDLE(d), (unsigned long long)d->size, d->flags);
    if (fail) return REJECT;
    *out = HANDLE(CUexternalMemory, 501 + memories++);
    return CUDA_SUCCESS;
}
static CUresult CUDAAPI import_semaphore(CUexternalSemaphore *out, const CUDA_EXTERNAL_SEMAPHORE_HANDLE_DESC *d)
{
    int fail = event("import-sem");
    printf("(%u,%zu,%u)", d->type, EXTERNAL_HANDLE(d), d->flags);
    if (fail) return REJECT;
    *out = HANDLE(CUexternalSemaphore, 601 + semaphores++);
    return CUDA_SUCCESS;
}
static void VKAPI_CALL layout(VkDevice d, VkImage image, const VkImageSubresource *s, VkSubresourceLayout *out)
{
    event("layout");
    printf("(%zu,%u,%u,%u)", (size_t)image, s->aspectMask, s->mipLevel, s->arrayLayer);
    out->offset = UINT64_C(0x100000013) + (size_t)image * 1024 + s->aspectMask;
}
static CUresult CUDAAPI map_array(CUmipmappedArray *out, CUexternalMemory mem,
                                 const CUDA_EXTERNAL_MEMORY_MIPMAPPED_ARRAY_DESC *d)
{
    int fail = event("map-array");
    if (check_offsets && d->offset) bad_offsets++;
    printf("(%zu,%llu,%zu,%zu,%zu,%u,%u,%u,%u)", (size_t)mem,(unsigned long long)d->offset,
           d->arrayDesc.Width, d->arrayDesc.Height, d->arrayDesc.Depth, d->arrayDesc.Format,
           d->arrayDesc.NumChannels, d->arrayDesc.Flags, d->numLevels);
    if (fail) return REJECT;
    *out = HANDLE(CUmipmappedArray, 701 + mappings++);
    return CUDA_SUCCESS;
}
static CUresult CUDAAPI get_level(CUarray *out, CUmipmappedArray mma, unsigned level)
{
    int fail = event("level");
    printf("(%zu,%u)", (size_t)mma, level);
    if (fail) return REJECT;
    *out = HANDLE(CUarray, 801 + arrays++);
    return CUDA_SUCCESS;
}
static CUresult semaphore_event(const char *name, const CUexternalSemaphore *sem,
                                const CUDA_EXTERNAL_SEMAPHORE_SIGNAL_PARAMS *params, unsigned n, CUstream stream)
{
    int fail = event(name);
    printf("(%u,%zu", n, (size_t)stream);
    for (unsigned i = 0; i < n; i++)
        printf(",%zu/%llu/%u", (size_t)sem[i], (unsigned long long)params[i].params.fence.value, params[i].flags);
    printf(")");
    return fail ? REJECT : CUDA_SUCCESS;
}
static CUresult CUDAAPI wait_sems(const CUexternalSemaphore *sem, const CUDA_EXTERNAL_SEMAPHORE_WAIT_PARAMS *p,
                                 unsigned n, CUstream s)
{
    return semaphore_event("wait", sem, p, n, s);
}
static CUresult CUDAAPI signal_sems(const CUexternalSemaphore *sem, const CUDA_EXTERNAL_SEMAPHORE_SIGNAL_PARAMS *p,
                                   unsigned n, CUstream s)
{
    return semaphore_event("signal", sem, p, n, s);
}
static CUresult CUDAAPI copy_2d(const CUDA_MEMCPY2D *c, CUstream stream)
{
    int fail = event("copy");
    printf("(%zu,%u,%zu,%zu,%zu,%zu,%zu,%u,%zu,%zu,%zu,%zu,%zu,%zu,%zu)", (size_t)stream,
           c->srcMemoryType, (size_t)c->srcDevice, (size_t)c->srcArray, c->srcPitch, c->srcXInBytes, c->srcY,
           c->dstMemoryType, (size_t)c->dstDevice, (size_t)c->dstArray, c->dstPitch, c->dstXInBytes, c->dstY,
           c->WidthInBytes, c->Height);
    return fail ? REJECT : CUDA_SUCCESS;
}
static CUresult CUDAAPI destroy_mem(CUexternalMemory h)
{
    int fail = event("destroy-mem");
    printf("(%zu)", (size_t)h);
    return fail ? REJECT : CUDA_SUCCESS;
}
static CUresult CUDAAPI destroy_sem(CUexternalSemaphore h)
{
    int fail = event("destroy-sem");
    printf("(%zu)", (size_t)h);
    return fail ? REJECT : CUDA_SUCCESS;
}
static CUresult CUDAAPI destroy_array(CUmipmappedArray h)
{
    int fail = event("destroy-array");
    printf("(%zu)", (size_t)h);
    return fail ? REJECT : CUDA_SUCCESS;
}

static void nofree(void *opaque, uint8_t *data) {}
static int cases;
enum Cache { COLD, REUSE, MISSING_MEMORY, MISSING_SEM };

static int check(int upload, enum AVPixelFormat fmt, int image_count, enum Cache mode,
                 const char *failure, int nth, int expected)
{
    CudaFunctions callbacks = {
        .cuGetErrorName=error_text, .cuGetErrorString=error_text, .cuCtxPushCurrent=push, .cuCtxPopCurrent=pop,
        .cuImportExternalMemory=import_memory, .cuImportExternalSemaphore=import_semaphore,
        .cuExternalMemoryGetMappedMipmappedArray=map_array, .cuMipmappedArrayGetLevel=get_level,
        .cuWaitExternalSemaphoresAsync=wait_sems, .cuSignalExternalSemaphoresAsync=signal_sems, .cuMemcpy2DAsync=copy_2d,
        .cuDestroyExternalMemory=destroy_mem, .cuDestroyExternalSemaphore=destroy_sem, .cuMipmappedArrayDestroy=destroy_array,
    };
    AVVkFrame frame = { .internal = av_mallocz(sizeof(*frame.internal)) };
    AVCUDADeviceContextInternal cuda_internal = { .cuda_dl = &callbacks };
    AVCUDADeviceContext cu = { .internal = &cuda_internal, .cuda_ctx = HANDLE(CUcontext, 13), .stream = HANDLE(CUstream, 17) };
    AVHWDeviceContext cuda_dev = { .hwctx = &cu };
    AVHWFramesContext cuda_fc = { .device_ctx = &cuda_dev, .sw_format = fmt };
    AVBufferRef *fc_ref = av_buffer_create((uint8_t *)&cuda_fc, sizeof(cuda_fc), nofree, NULL, 0);
    VulkanDevicePriv p = { 0 };
    VulkanFramesPriv fp = { 0 };
    AVHWDeviceContext vk_dev = { .hwctx = &p };
    AVHWFramesContext hwfc = { .device_ctx=&vk_dev, .hwctx=&fp, .sw_format=fmt, .width=63, .height=35 };
    AVFrame vk = { .data = { (uint8_t *)&frame }, .format=AV_PIX_FMT_VULKAN };
    AVFrame cuda = { .format=AV_PIX_FMT_CUDA, .hw_frames_ctx=fc_ref };
    AVFrame *dst = upload ? &vk : &cuda;
    int planes = av_pix_fmt_count_planes(fmt), ret = 0;
    if (!frame.internal || !fc_ref || pthread_mutex_init(&frame.internal->update_mutex, NULL)) abort();
#ifdef _WIN32
    p.vkctx.vkfn.GetMemoryWin32HandleKHR = mem_win;
    p.vkctx.vkfn.GetSemaphoreWin32HandleKHR = sem_win;
    if (mode != MISSING_MEMORY) p.vkctx.extensions |= FF_VK_EXT_EXTERNAL_WIN32_MEMORY;
    if (mode != MISSING_SEM) p.vkctx.extensions |= FF_VK_EXT_EXTERNAL_WIN32_SEM;
#else
    p.vkctx.vkfn.GetMemoryFdKHR = mem_fd;
    p.vkctx.vkfn.GetSemaphoreFdKHR = sem_fd;
    if (mode != MISSING_MEMORY) p.vkctx.extensions |= FF_VK_EXT_EXTERNAL_FD_MEMORY;
    if (mode != MISSING_SEM) p.vkctx.extensions |= FF_VK_EXT_EXTERNAL_FD_SEM;
#endif
    p.vkctx.vkfn.GetImageSubresourceLayout = layout;
    for (int i=0; i<planes; i++) {
        if (i < image_count) {
            frame.img[i] = HANDLE(VkImage, 101+i); frame.mem[i] = HANDLE(VkDeviceMemory, 201+i);
            frame.sem[i] = HANDLE(VkSemaphore, 301+i); frame.size[i] = UINT64_C(0x100001234) + i * 998;
        }
        frame.sem_value[i] = i ? UINT64_MAX - i + 1 : UINT64_C(0x100000079);
        cuda.data[i] = HANDLE(uint8_t *, 11001 + 1001*i); cuda.linesize[i] = 241 + 29*i;
    }
    destination_ref = dst->buf[0] = av_buffer_alloc(1);
    cuda_source_ref = fc_ref;
    cuda_cache_ref = NULL;
    memories = semaphores = mappings = arrays = events = fault_calls = 0;
    target_call = nth;
    fault = failure;
    printf("%03d %s fmt=%d images=%d mode=%d fault=%s/%d",++cases, upload ? "upload" : "download",
           fmt, image_count, mode, fault ? fault : "-", nth);
    for (int pass=0; pass < (mode == REUSE ? 2 : 1); pass++) {
        ret = upload ? ff_hwcontext_type_vulkan.transfer_data_to(&hwfc, &vk, &cuda)
                     : ff_hwcontext_type_vulkan.transfer_data_from(&hwfc, &cuda, &vk);
        printf(" result(%d,%d,%d,%d", ret, av_buffer_get_ref_count(fc_ref), !!frame.internal, !!dst->buf[0]);
        for (int i=0; i<planes; i++) printf(",%"PRIu64, frame.sem_value[i]);
        printf(")");
        if (ret < 0) break;
    }
    if (frame.internal) vulkan_free_internal(&frame);
    printf(" final(%d,%d) events=%d\n",av_buffer_get_ref_count(fc_ref),!!frame.internal,events);
    int bad = ret != expected || (failure && fault_calls < nth) || av_buffer_get_ref_count(fc_ref)!=1 || frame.internal;
    if (bad) fprintf(stderr,"case %d returned %d expected %d, fault reached %d times\n",cases,ret,expected,fault_calls);
    av_buffer_unref(&fc_ref);
    av_buffer_unref(&dst->buf[0]);
    return bad;
}
static int suite(void)
{
    int errors=0;
    av_log_set_level(AV_LOG_QUIET);
    const enum AVPixelFormat fmts[]={AV_PIX_FMT_GRAY8,AV_PIX_FMT_NV12,AV_PIX_FMT_P010,AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P16};
    for(int up=0;up<2;up++) {
        for(int k=0;k<FF_ARRAY_ELEMS(fmts);k++) {
            int n=av_pix_fmt_count_planes(fmts[k]);
            for(int img=1;img<=n;img++)
                for(int m=COLD;m<=REUSE;m++) errors+=check(up,fmts[k],img,m,NULL,1,0);
        }
        errors+=check(up,AV_PIX_FMT_NV12,1,MISSING_MEMORY,NULL,1,AVERROR(ENOSYS));
        errors+=check(up,AV_PIX_FMT_NV12,1,MISSING_SEM,NULL,1,AVERROR(ENOSYS));
        errors+=check(up,AV_PIX_FMT_NV12,2,COLD,"prepare",1,AVERROR(EBUSY));
        errors+=check(up,AV_PIX_FMT_NV12,2,COLD,"prepare",2,AVERROR(EBUSY));
        errors+=check(up,AV_PIX_FMT_NV12,2,COLD,"cache-ref",1,AVERROR(ENOMEM));
        const char *single[]={"push","wait","signal"};
        for(int i=0;i<FF_ARRAY_ELEMS(single);i++)
            errors+=check(up,AV_PIX_FMT_NV12,2,COLD,single[i],1,AVERROR_EXTERNAL);
        const char *both[]={"mem-fd","import-mem","sem-fd","import-sem","map-array","level","copy"};
        for(int i=0;i<FF_ARRAY_ELEMS(both);i++)
            for(int nth=1;nth<=2;nth++) errors+=check(up,AV_PIX_FMT_NV12,2,COLD,both[i],nth,AVERROR_EXTERNAL);
        const char *ignored[]={"pop","destroy-sem","destroy-array","destroy-mem"};
        for(int i=0;i<FF_ARRAY_ELEMS(ignored);i++)
            errors+=check(up,AV_PIX_FMT_NV12,2,COLD,ignored[i],1,0);
        errors+=check(up,AV_PIX_FMT_NV12,2,REUSE,"copy",4,AVERROR_EXTERNAL);
    }
    return errors;
}
int main(int argc, char **argv)
{
    int errors=0;
    av_log_set_level(AV_LOG_QUIET);
    if (argc > 1 && !strcmp(argv[1], "four-plane")) {
        /* YUVA420P uses four distinct Vk images. Each mapped CUDA array
         * therefore begins at offset zero in its own imported allocation. */
        check_offsets = 1;
        for (int up=0; up<2; up++)
            errors += check(up, AV_PIX_FMT_YUVA420P, 4, REUSE, NULL, 1, 0);
        errors += bad_offsets;
    } else {
#ifdef _WIN32
        for (win8=0; win8<=1; win8++) {
            printf("Windows handle class: %s\n", win8 ? "opaque WIN32" : "opaque WIN32 KMT");
            errors += suite();
        }
#else
        errors = suite();
#endif
    }
    fprintf(stderr,"%d cases, %d outcome mismatches\n",cases,errors);
    return !!errors;
}
