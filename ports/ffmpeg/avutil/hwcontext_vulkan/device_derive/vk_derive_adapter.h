/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_derive_api.h>

typedef struct FFVkDeriveCall {
    AVHWDeviceContext *dst;
    AVHWDeviceContext *src;
    AVDictionary *opts;
    int flags;
    VulkanDeviceSelection select;
} FFVkDeriveCall;

#define VKDER ((FFVkDeriveCall *)(uintptr_t)s)

bool ff_vkderive_sources(uint64_t s, uint64_t *source, uint64_t *va, uint64_t *drm, uint64_t *cuda, uint64_t *enabled)
{
    *source = VKDER->src->type;
    *va = AV_HWDEVICE_TYPE_VAAPI;
    *drm = AV_HWDEVICE_TYPE_DRM;
    *cuda = AV_HWDEVICE_TYPE_CUDA;
    *enabled = CONFIG_VAAPI | (CONFIG_LIBDRM << 1) | (CONFIG_CUDA << 2);
    return true;
}

bool ff_vkderive_display_pci(uint64_t s, uint64_t *success, uint64_t *supported, uint64_t *value)
{
    *success = *supported = *value = 0;
#if CONFIG_VAAPI
#if VA_CHECK_VERSION(1, 15, 0)
    AVVAAPIDeviceContext *hw = VKDER->src->hwctx;
    VADisplayAttribute attr = { .type = VADisplayPCIID };
    VAStatus ret = vaGetDisplayAttributes(hw->display, &attr, 1);
    *success = ret == VA_STATUS_SUCCESS;
    *supported = attr.flags != VA_DISPLAY_ATTRIB_NOT_SUPPORTED;
    *value = (uint32_t)attr.value;
#endif
#endif
    return true;
}

bool ff_vkderive_va_vendor(uint64_t s, uint64_t *name)
{
#if CONFIG_VAAPI
    *name = (uintptr_t)vaQueryVendorString(((AVVAAPIDeviceContext *)VKDER->src->hwctx)->display);
#else
    *name = 0;
#endif
    return true;
}

bool ff_vkderive_byte_at(uint64_t ptr, uint64_t i, uint64_t *byte)
{
    *byte = ((const uint8_t *)(uintptr_t)ptr)[i];
    return true;
}

bool ff_vkderive_report(uint64_t s, uint64_t reason)
{
    av_log(VKDER->dst, AV_LOG_ERROR, reason ? "Unable to get UUID from CUDA!\n" : "Unable to get device info from VAAPI!\n");
    return true;
}

bool ff_vkderive_stat_node(uint64_t s, uint64_t *success, uint64_t *maj, uint64_t *min)
{
    *success = *maj = *min = 0;
#if CONFIG_LIBDRM
    struct stat node;
    int fd = ((AVDRMDeviceContext *)VKDER->src->hwctx)->fd;
    if (fstat(fd, &node)) {
        av_log(VKDER->dst, AV_LOG_ERROR, "Unable to get node info from DRM fd: %s!\n", av_err2str(AVERROR(errno)));
    } else {
        *success = 1;
        *maj = major(node.st_dev);
        *min = minor(node.st_dev);
    }
#endif
    return true;
}

bool ff_vkderive_drm_device(uint64_t s, uint64_t *ptr)
{
    *ptr = 0;
#if CONFIG_LIBDRM
    drmDevice *device;
    int fd = ((AVDRMDeviceContext *)VKDER->src->hwctx)->fd;
    if (drmGetDevice(fd, &device))
        av_log(VKDER->dst, AV_LOG_ERROR, "Unable to get device info from DRM fd: %s!\n", av_err2str(AVERROR(errno)));
    else
        *ptr = (uintptr_t)device;
#endif
    return true;
}

bool ff_vkderive_drm_bus(uint64_t ptr, uint64_t *pci)
{
#if CONFIG_LIBDRM
    *pci = ((drmDevice *)(uintptr_t)ptr)->bustype == DRM_BUS_PCI;
#else
    *pci = 0;
#endif
    return true;
}

bool ff_vkderive_drm_pci(uint64_t ptr, uint64_t *device)
{
#if CONFIG_LIBDRM
    *device = ((drmDevice *)(uintptr_t)ptr)->deviceinfo.pci->device_id;
#else
    *device = 0;
#endif
    return true;
}

bool ff_vkderive_drm_free(uint64_t ptr)
{
#if CONFIG_LIBDRM
    drmDevice *device = (drmDevice *)(uintptr_t)ptr;
    drmFreeDevice(&device);
#endif
    return true;
}

bool ff_vkderive_cuda_uuid(uint64_t s, uint64_t *success)
{
#if CONFIG_CUDA
    AVHWDeviceContext *cuda_cu = VKDER->src;
    AVCUDADeviceContext *hw = cuda_cu->hwctx;
    CudaFunctions *cu = hw->internal->cuda_dl;
    int ret = CHECK_CU(cu->cuDeviceGetUuid((CUuuid *)&VKDER->select.uuid, hw->internal->cuda_device));
    *success = ret >= 0;
#else
    *success = 0;
#endif
    return true;
}

bool ff_vkderive_create(uint64_t s, uint64_t pci, uint64_t vendor, uint64_t maj, uint64_t min,
                        uint64_t has_drm, uint64_t has_uuid, uint64_t disable, uint64_t *status)
{
    VKDER->select.pci_device = pci;
    VKDER->select.vendor_id = vendor;
    VKDER->select.drm_major = maj;
    VKDER->select.drm_minor = min;
    VKDER->select.has_drm = has_drm;
    VKDER->select.has_uuid = has_uuid;
    *status = vulkan_device_create_internal(VKDER->dst, &VKDER->select, disable, VKDER->opts, VKDER->flags);
    return true;
}

static int vulkan_device_derive(AVHWDeviceContext *ctx, AVHWDeviceContext *source, AVDictionary *opts, int flags)
{
    FFVkDeriveCall call = { .dst = ctx, .src = source, .opts = opts, .flags = flags };
    uint64_t status;
    av_assert0(vive_vkderive_derive((uintptr_t)&call, AVERROR_EXTERNAL, AVERROR(ENOSYS), &status));
    return (int)status;
}

#undef VKDER
