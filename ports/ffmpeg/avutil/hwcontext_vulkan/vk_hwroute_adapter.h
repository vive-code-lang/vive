/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwroute_api.h>

typedef int (*FFVKHWMapFn)(AVHWFramesContext *,AVFrame *,const AVFrame *,int);
typedef int (*FFVKHWTransferFn)(AVHWFramesContext *,AVFrame *,const AVFrame *);
typedef struct FFVKHWRoute {
    AVHWFramesContext *ctx;
    AVFrame *dst;
    const AVFrame *src;
    int flags;
} FFVKHWRoute;

bool ff_vkhwr_map(uint64_t key,uint64_t callback,uint64_t *status)
{
    FFVKHWRoute *j=(FFVKHWRoute *)(uintptr_t)key;
    *status=(int64_t)((FFVKHWMapFn)(uintptr_t)callback)(j->ctx,j->dst,j->src,j->flags); return true;
}
bool ff_vkhwr_cuda(uint64_t key,uint64_t callback,uint64_t *status)
{
    FFVKHWRoute *j=(FFVKHWRoute *)(uintptr_t)key;
    *status=(int64_t)((FFVKHWTransferFn)(uintptr_t)callback)(j->ctx,j->dst,j->src); return true;
}
bool ff_vkhwr_software(uint64_t key,uint64_t upload,uint64_t *status)
{
    FFVKHWRoute *j=(FFVKHWRoute *)(uintptr_t)key;
    AVFrame *sw = upload ? (AVFrame *)j->src : j->dst;
    AVFrame *hw = upload ? j->dst : (AVFrame *)j->src;
    *status=(int64_t)vulkan_transfer_frame(j->ctx,sw,hw,(int)upload); return true;
}
static int ff_vkhwr_mapping(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src,int flags,int import)
{
    FFVKHWRoute j={ctx,dst,src,flags};
    FFVKHWMapFn drm=NULL,vaapi=NULL;
    const VulkanDevicePriv *p=ctx->device_ctx->hwctx;
#if CONFIG_LIBDRM
    drm=import ? vulkan_map_from_drm : vulkan_map_to_drm;
#if CONFIG_VAAPI
    vaapi=import ? vulkan_map_from_vaapi : vulkan_map_to_vaapi;
#endif
#endif
    uint64_t status;
    av_assert0(vive_vkhwr_map((uintptr_t)&j,(unsigned)(import ? src->format : dst->format),AV_PIX_FMT_DRM_PRIME,
                             AV_PIX_FMT_VAAPI,(uintptr_t)drm,(uintptr_t)vaapi,
                             !!(p->vkctx.extensions & FF_VK_EXT_DRM_MODIFIER_FLAGS),AVERROR(ENOSYS),&status));
    return (int)status;
}
static int ff_vkhwr_transfer(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src,int upload)
{
    FFVKHWRoute j={ctx,dst,src,0};
    FFVKHWTransferFn callback=NULL;
    const VulkanDevicePriv *p=ctx->device_ctx->hwctx;
    const AVFrame *other=upload ? src : dst;
#if CONFIG_CUDA
    callback=upload ? vulkan_transfer_data_from_cuda : vulkan_transfer_data_to_cuda;
#endif
#ifdef _WIN32
    const FFVulkanExtensions memory=FF_VK_EXT_EXTERNAL_WIN32_MEMORY, semaphore=FF_VK_EXT_EXTERNAL_WIN32_SEM;
#else
    const FFVulkanExtensions memory=FF_VK_EXT_EXTERNAL_FD_MEMORY, semaphore=FF_VK_EXT_EXTERNAL_FD_SEM;
#endif
    uint64_t status;
    av_assert0(vive_vkhwr_transfer((uintptr_t)&j,upload,(unsigned)other->format,AV_PIX_FMT_CUDA,
                                  (uintptr_t)callback,(uintptr_t)other->hw_frames_ctx,
                                  !!(p->vkctx.extensions & memory),!!(p->vkctx.extensions & semaphore),AVERROR(ENOSYS),&status));
    return (int)status;
}
static int vulkan_map_to(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src,int flags)
{
    return ff_vkhwr_mapping(ctx,dst,src,flags,1);
}
static int vulkan_map_from(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src,int flags)
{
    return ff_vkhwr_mapping(ctx,dst,src,flags,0);
}
static int vulkan_transfer_data_to(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src)
{
    return ff_vkhwr_transfer(ctx,dst,src,1);
}
static int vulkan_transfer_data_from(AVHWFramesContext *ctx,AVFrame *dst,const AVFrame *src)
{
    return ff_vkhwr_transfer(ctx,dst,src,0);
}
static int vulkan_frames_derive_to(AVHWFramesContext *dst, AVHWFramesContext *src, int flags)
{
    return vulkan_frames_init(dst);
}
