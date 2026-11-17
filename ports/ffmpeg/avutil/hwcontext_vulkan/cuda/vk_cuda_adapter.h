/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_cuda_api.h>

typedef struct FFVkCUDACall {
    AVHWFramesContext *hwfc;
    AVFrame *dst;
    const AVFrame *cuda_frame;
    AVVkFrame *frame;
    AVHWDeviceContext *cuda_ctx;
    const AVPixFmtDescriptor *format;
    size_t offsets[AV_NUM_DATA_POINTERS];
    CUDA_EXTERNAL_SEMAPHORE_WAIT_PARAMS wait[AV_NUM_DATA_POINTERS];
    CUDA_EXTERNAL_SEMAPHORE_SIGNAL_PARAMS signal[AV_NUM_DATA_POINTERS];
} FFVkCUDACall;

#define VKCU_WORD(x) ((uint64_t)(uintptr_t)(x))
#define VKCU ((FFVkCUDACall *)(uintptr_t)word)
#define VKCU_PRIVATE (VKCU->frame->internal)
#define VKCU_DEV ((VulkanDevicePriv *)VKCU->hwfc->device_ctx->hwctx)
#define VKCU_FN (&VKCU_DEV->vkctx.vkfn)
#define VKCU_CUDA ((AVCUDADeviceContext *)VKCU->cuda_ctx->hwctx)
#define VKCU_DRIVER() \
    AVHWDeviceContext *cuda_cu = VKCU->cuda_ctx; \
    CudaFunctions *cu = VKCU_CUDA->internal->cuda_dl

bool ff_vkcuda_cached(uint64_t word, uint64_t *present)
{
    *present = !!VKCU_PRIVATE->cuda_fc_ref;
    return true;
}

bool ff_vkcuda_cache_ref(uint64_t word, uint64_t *status)
{
    VKCU_PRIVATE->cuda_fc_ref = av_buffer_ref(VKCU->cuda_frame->hw_frames_ctx);
    *status = VKCU_PRIVATE->cuda_fc_ref ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vkcuda_platform(uint64_t *mode)
{
#ifdef _WIN32
    *mode = IsWindows8OrGreater() ? 2 : 1;
#else
    *mode = 0;
#endif
    return true;
}

bool ff_vkcuda_vk_export(uint64_t word, uint64_t i, uint64_t semaphore, uint64_t mode,
                         uint64_t *status, uint64_t *handle)
{
    AVVulkanDeviceContext *hw = &VKCU_DEV->p;
    VkResult ret;
    const char *error;
#ifdef _WIN32
    HANDLE os_handle = NULL;
    if (semaphore) {
        VkSemaphoreGetWin32HandleInfoKHR info = {
            .sType = VK_STRUCTURE_TYPE_SEMAPHORE_GET_WIN32_HANDLE_INFO_KHR, .semaphore = VKCU->frame->sem[i],
            .handleType = mode == 2 ? VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_BIT : VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_WIN32_KMT_BIT,
        };
        ret = VKCU_FN->GetSemaphoreWin32HandleKHR(hw->act_dev, &info, &os_handle);
        error = "Failed to export semaphore: %s\n";
    } else {
        VkMemoryGetWin32HandleInfoKHR info = {
            .sType = VK_STRUCTURE_TYPE_MEMORY_GET_WIN32_HANDLE_INFO_KHR, .memory = VKCU->frame->mem[i],
            .handleType = mode == 2 ? VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32_BIT : VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32_KMT_BIT,
        };
        ret = VKCU_FN->GetMemoryWin32HandleKHR(hw->act_dev, &info, &os_handle);
        error = "Unable to export the image as a Win32 Handle: %s!\n";
    }
    *handle = VKCU_WORD(os_handle);
#else
    int fd = -1;
    if (semaphore) {
        VkSemaphoreGetFdInfoKHR info = {
            .sType = VK_STRUCTURE_TYPE_SEMAPHORE_GET_FD_INFO_KHR, .semaphore = VKCU->frame->sem[i],
            .handleType = VK_EXTERNAL_SEMAPHORE_HANDLE_TYPE_OPAQUE_FD_BIT,
        };
        ret = VKCU_FN->GetSemaphoreFdKHR(hw->act_dev, &info, &fd);
        error = "Failed to export semaphore: %s\n";
    } else {
        VkMemoryGetFdInfoKHR info = {
            .sType = VK_STRUCTURE_TYPE_MEMORY_GET_FD_INFO_KHR, .memory = VKCU->frame->mem[i],
            .handleType = VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT_KHR,
        };
        ret = VKCU_FN->GetMemoryFdKHR(hw->act_dev, &info, &fd);
        error = "Unable to export the image as a FD: %s!\n";
    }
    *handle = fd;
#endif
    if (ret != VK_SUCCESS)
        av_log(VKCU->hwfc->device_ctx, AV_LOG_ERROR, error, ff_vk_ret2str(ret));
    *status = ret == VK_SUCCESS ? 0 : AVERROR_EXTERNAL;
    return true;
}

bool ff_vkcuda_keep_handle(uint64_t word, uint64_t i, uint64_t semaphore, uint64_t handle)
{
#ifdef _WIN32
    if (semaphore)
        VKCU_PRIVATE->ext_sem_handle[i] = (HANDLE)(uintptr_t)handle;
    else
        VKCU_PRIVATE->ext_mem_handle[i] = (HANDLE)(uintptr_t)handle;
#endif
    return true;
}

bool ff_vkcuda_cu_import(uint64_t word, uint64_t i, uint64_t semaphore, uint64_t mode,
                         uint64_t handle, uint64_t *status)
{
    VKCU_DRIVER();
    int err;
    if (semaphore) {
        CUDA_EXTERNAL_SEMAPHORE_HANDLE_DESC desc = {
#ifdef _WIN32
            .type = 10, /* TIMELINE_SEMAPHORE_WIN32 in newer CUDA headers */
            .handle.win32.handle = (HANDLE)(uintptr_t)handle,
#else
            .type = 9, /* TIMELINE_SEMAPHORE_FD */
            .handle.fd = (int)handle,
#endif
        };
        err = CHECK_CU(cu->cuImportExternalSemaphore(&VKCU_PRIVATE->cu_sem[i], &desc));
    } else {
        CUDA_EXTERNAL_MEMORY_HANDLE_DESC desc = {
            .size = VKCU->frame->size[i],
#ifdef _WIN32
            .type = mode == 2 ? CU_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32 : CU_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32_KMT,
            .handle.win32.handle = (HANDLE)(uintptr_t)handle,
#else
            .type = CU_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD,
            .handle.fd = (int)handle,
#endif
        };
        err = CHECK_CU(cu->cuImportExternalMemory(&VKCU_PRIVATE->ext_mem[i], &desc));
    }
    *status = err < 0 ? AVERROR_EXTERNAL : 0;
    return true;
}

bool ff_vkcuda_close_fd(uint64_t handle)
{
#ifndef _WIN32
    close((int)handle);
#endif
    return true;
}

bool ff_vkcuda_image_count(uint64_t word, uint64_t *n)
{
    *n = ff_vk_count_images(VKCU->frame);
    return true;
}

bool ff_vkcuda_image_layout(uint64_t word, uint64_t i, uint64_t image, uint64_t aspect)
{
    static const VkImageAspectFlags aspects[] = {
        VK_IMAGE_ASPECT_MEMORY_PLANE_0_BIT_EXT, VK_IMAGE_ASPECT_MEMORY_PLANE_1_BIT_EXT, VK_IMAGE_ASPECT_MEMORY_PLANE_2_BIT_EXT,
    };
    VkImageSubresource sub = { .aspectMask = aspects[aspect] };
    VkSubresourceLayout layout = { 0 };
    VKCU_FN->GetImageSubresourceLayout(VKCU_DEV->p.act_dev, VKCU->frame->img[image], &sub, &layout);
    VKCU->offsets[i] = layout.offset;
    return true;
}

bool ff_vkcuda_pixel_info(uint64_t word, uint64_t *planes, uint64_t *depth)
{
    *planes = av_pix_fmt_count_planes(VKCU->hwfc->sw_format);
    VKCU->format = av_pix_fmt_desc_get(VKCU->hwfc->sw_format);
    *depth = VKCU->format->comp[0].depth;
    return true;
}

bool ff_vkcuda_dimensions(uint64_t word, uint64_t i, uint64_t *width, uint64_t *height, uint64_t *step)
{
    uint32_t w, h;
    get_plane_wh(&w, &h, VKCU->hwfc->sw_format, VKCU->hwfc->width, VKCU->hwfc->height, i);
    *width = w;
    *height = h;
    *step = VKCU->format->comp[i].step;
    return true;
}

bool ff_vkcuda_map_array(uint64_t word, uint64_t i, uint64_t image, uint64_t channels, uint64_t wide,
                         uint64_t w, uint64_t h, uint64_t *status)
{
    VKCU_DRIVER();
    CUDA_EXTERNAL_MEMORY_MIPMAPPED_ARRAY_DESC desc = {
        .offset = VKCU->offsets[i], .arrayDesc = { .Width = w, .Height = h,
            .Format = wide ? CU_AD_FORMAT_UNSIGNED_INT16 : CU_AD_FORMAT_UNSIGNED_INT8, .NumChannels = channels },
        .numLevels = 1,
    };
    int err = CHECK_CU(cu->cuExternalMemoryGetMappedMipmappedArray(&VKCU_PRIVATE->cu_mma[i], VKCU_PRIVATE->ext_mem[image], &desc));
    *status = err < 0 ? AVERROR_EXTERNAL : 0;
    return true;
}

bool ff_vkcuda_array_level(uint64_t word, uint64_t i, uint64_t *status)
{
    VKCU_DRIVER();
    int err = CHECK_CU(cu->cuMipmappedArrayGetLevel(&VKCU_PRIVATE->cu_array[i], VKCU_PRIVATE->cu_mma[i], 0));
    *status = err < 0 ? AVERROR_EXTERNAL : 0;
    return true;
}

bool ff_vkcuda_free_internal(uint64_t word)
{
    vulkan_free_internal(VKCU->frame);
    return true;
}

bool ff_vkcuda_prepare(uint64_t word, uint64_t importing, uint64_t *status)
{
    VulkanFramesPriv *fp = VKCU->hwfc->hwctx;
    *status = prepare_frame(VKCU->hwfc, &fp->upload_exec, VKCU->frame,
                            importing ? PREP_MODE_EXTERNAL_IMPORT : PREP_MODE_EXTERNAL_EXPORT);
    return true;
}

bool ff_vkcuda_ctx_push(uint64_t word, uint64_t *status)
{
    VKCU_DRIVER();
    *status = CHECK_CU(cu->cuCtxPushCurrent(VKCU_CUDA->cuda_ctx));
    return true;
}

bool ff_vkcuda_ctx_pop(uint64_t word)
{
    VKCU_DRIVER();
    CUcontext dummy;
    CHECK_CU(cu->cuCtxPopCurrent(&dummy));
    return true;
}

bool ff_vkcuda_timeline(uint64_t word, uint64_t i, uint64_t *value)
{
    *value = VKCU->frame->sem_value[i];
    return true;
}

bool ff_vkcuda_fence_params(uint64_t word, uint64_t i, uint64_t wait, uint64_t signal)
{
    VKCU->wait[i].params.fence.value = wait;
    VKCU->signal[i].params.fence.value = signal;
    return true;
}

bool ff_vkcuda_sem_wait(uint64_t word, uint64_t n, uint64_t *status)
{
    VKCU_DRIVER();
    *status = CHECK_CU(cu->cuWaitExternalSemaphoresAsync(VKCU_PRIVATE->cu_sem, VKCU->wait, n, VKCU_CUDA->stream));
    return true;
}

bool ff_vkcuda_plane_copy(uint64_t word, uint64_t i, uint64_t to_cuda, uint64_t row_bytes,
                          uint64_t height, uint64_t *status)
{
    VKCU_DRIVER();
    const AVFrame *f = VKCU->cuda_frame;
    CUDA_MEMCPY2D copy = { 0 };
    if (to_cuda) {
        copy.dstMemoryType = CU_MEMORYTYPE_DEVICE;
        copy.dstDevice = (CUdeviceptr)f->data[i];
        copy.dstPitch = f->linesize[i];
        copy.srcMemoryType = CU_MEMORYTYPE_ARRAY;
        copy.srcArray = VKCU_PRIVATE->cu_array[i];
    } else {
        copy.srcMemoryType = CU_MEMORYTYPE_DEVICE;
        copy.srcDevice = (CUdeviceptr)f->data[i];
        copy.srcPitch = f->linesize[i];
        copy.dstMemoryType = CU_MEMORYTYPE_ARRAY;
        copy.dstArray = VKCU_PRIVATE->cu_array[i];
    }
    copy.WidthInBytes = row_bytes;
    copy.Height = height;
    *status = CHECK_CU(cu->cuMemcpy2DAsync(&copy, VKCU_CUDA->stream));
    return true;
}

bool ff_vkcuda_sem_signal(uint64_t word, uint64_t n, uint64_t *status)
{
    VKCU_DRIVER();
    *status = CHECK_CU(cu->cuSignalExternalSemaphoresAsync(VKCU_PRIVATE->cu_sem, VKCU->signal, n, VKCU_CUDA->stream));
    return true;
}

bool ff_vkcuda_set_timeline(uint64_t word, uint64_t i, uint64_t value)
{
    VKCU->frame->sem_value[i] = value;
    return true;
}

bool ff_vkcuda_drop_output(uint64_t word)
{
    av_buffer_unref(&VKCU->dst->buf[0]);
    return true;
}

bool ff_vkcuda_copied(uint64_t word, uint64_t to_cuda)
{
    av_log(VKCU->hwfc, AV_LOG_VERBOSE, to_cuda ? "Transferred Vulkan image to CUDA!\n" : "Transferred CUDA image to Vulkan!\n");
    return true;
}

bool ff_vkcuda_cached_planes(uint64_t word, uint64_t *planes)
{
    AVHWFramesContext *fc = (AVHWFramesContext *)VKCU_PRIVATE->cuda_fc_ref->data;
    VKCU->cuda_ctx = fc->device_ctx;
    *planes = av_pix_fmt_count_planes(fc->sw_format);
    return true;
}

bool ff_vkcuda_resource(uint64_t word, uint64_t i, uint64_t kind, uint64_t *handle)
{
    switch (kind) {
    case 0: *handle = VKCU_WORD(VKCU_PRIVATE->cu_sem[i]); break;
    case 1: *handle = VKCU_WORD(VKCU_PRIVATE->cu_mma[i]); break;
    case 2: *handle = VKCU_WORD(VKCU_PRIVATE->ext_mem[i]); break;
#ifdef _WIN32
    case 3: *handle = VKCU_WORD(VKCU_PRIVATE->ext_sem_handle[i]); break;
    case 4: *handle = VKCU_WORD(VKCU_PRIVATE->ext_mem_handle[i]); break;
#endif
    }
    return true;
}

bool ff_vkcuda_destroy(uint64_t word, uint64_t kind, uint64_t handle)
{
    VKCU_DRIVER();
    switch (kind) {
    case 0: CHECK_CU(cu->cuDestroyExternalSemaphore((CUexternalSemaphore)(uintptr_t)handle)); break;
    case 1: CHECK_CU(cu->cuMipmappedArrayDestroy((CUmipmappedArray)(uintptr_t)handle)); break;
    case 2: CHECK_CU(cu->cuDestroyExternalMemory((CUexternalMemory)(uintptr_t)handle)); break;
#ifdef _WIN32
    case 3:
    case 4: CloseHandle((HANDLE)(uintptr_t)handle); break;
#endif
    }
    return true;
}

bool ff_vkcuda_unref_cache(uint64_t word)
{
    av_buffer_unref(&VKCU_PRIVATE->cuda_fc_ref);
    return true;
}

static void ff_vkcuda_release_internal(AVVkFrame *f)
{
    FFVkCUDACall call = { .frame = f };
#ifdef _WIN32
    const int windows = 1;
#else
    const int windows = 0;
#endif
    av_assert0(vive_vkcuda_release(VKCU_WORD(&call), windows));
}

static int ff_vkcuda_transfer(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *vulkan,
                              const AVFrame *cuda_frame, int to_cuda)
{
    AVHWFramesContext *fc = (AVHWFramesContext *)cuda_frame->hw_frames_ctx->data;
    FFVkCUDACall call = { .hwfc = hwfc, .dst = dst, .cuda_frame = cuda_frame,
                          .frame = (AVVkFrame *)vulkan->data[0], .cuda_ctx = fc->device_ctx };
    uint64_t status;
    av_assert0(vive_vkcuda_transfer(VKCU_WORD(&call), to_cuda, &status));
    return (int)status;
}

static int vulkan_transfer_data_from_cuda(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src)
{
    return ff_vkcuda_transfer(hwfc, dst, dst, src, 0);
}

static int vulkan_transfer_data_to_cuda(AVHWFramesContext *hwfc, AVFrame *dst, const AVFrame *src)
{
    return ff_vkcuda_transfer(hwfc, dst, src, dst, 1);
}

#undef VKCU_DRIVER
#undef VKCU_CUDA
#undef VKCU_FN
#undef VKCU_DEV
#undef VKCU_PRIVATE
#undef VKCU
#undef VKCU_WORD
