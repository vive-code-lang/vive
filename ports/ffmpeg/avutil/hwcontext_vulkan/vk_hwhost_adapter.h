/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwhost_api.h>
typedef struct FFVKHWHostCopy {
    AVHWFramesContext *fc;
    VulkanDevicePriv *device;
    AVFrame *hw, *sw;
    AVVkFrame *frame;
    const AVPixFmtDescriptor *desc;
    VkHostImageLayoutTransitionInfoEXT changes[AV_NUM_DATA_POINTERS];
} FFVKHWHostCopy;
static FFVKHWHostCopy *ff_vkhwh_job(uint64_t key) { return (FFVKHWHostCopy *)(uintptr_t)key; }

bool ff_vkhwh_shape(uint64_t key, uint64_t *images, uint64_t *planes, uint64_t *allowed)
{
    FFVKHWHostCopy *j = ff_vkhwh_job(key);
    *images = ff_vk_count_images(j->frame);
    *planes = FFMAX(0, av_pix_fmt_count_planes(j->sw->format));
    *allowed = j->device->vkctx.host_image_props.copySrcLayoutCount; return true;
}
bool ff_vkhwh_lock(uint64_t key)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    ((AVVulkanFramesContext *)j->fc->hwctx)->lock_frame(j->fc,j->frame); return true;
}
bool ff_vkhwh_unlock(uint64_t key)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    ((AVVulkanFramesContext *)j->fc->hwctx)->unlock_frame(j->fc,j->frame); return true;
}
bool ff_vkhwh_layout(uint64_t key, uint64_t i, uint64_t *out)
{
    *out=ff_vkhwh_job(key)->frame->layout[i]; return true;
}
bool ff_vkhwh_allowed(uint64_t key, uint64_t i, uint64_t *out)
{
    *out=ff_vkhwh_job(key)->device->vkctx.host_image_props.pCopySrcLayouts[i]; return true;
}
bool ff_vkhwh_append(uint64_t key, uint64_t pos, uint64_t i)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    j->changes[pos] = ff_vkhws_transition_info(j->frame, i, VK_IMAGE_LAYOUT_GENERAL); return true;
}
bool ff_vkhwh_wait(uint64_t key, uint64_t n)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    VkSemaphoreWaitInfo wait = { .sType=VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO, .pSemaphores=j->frame->sem,
        .pValues=j->frame->sem_value, .semaphoreCount=n };
    j->device->vkctx.vkfn.WaitSemaphores(j->device->p.act_dev, &wait, UINT64_MAX); return true;
}
bool ff_vkhwh_change(uint64_t key, uint64_t n)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    j->device->vkctx.vkfn.TransitionImageLayoutEXT(j->device->p.act_dev,n,j->changes); return true;
}
bool ff_vkhwh_plane(uint64_t key, uint64_t plane, uint64_t *w, uint64_t *h, uint64_t *stride, uint64_t *step)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key); uint32_t width,height;
    get_plane_wh(&width,&height,j->sw->format,j->sw->width,j->sw->height,(int)plane);
    *w=width; *h=height; *stride=(uint64_t)(int64_t)j->sw->linesize[plane]; *step=j->desc->comp[plane].step;
    return true;
}
bool ff_vkhwh_copy(uint64_t key, uint64_t upload, uint64_t plane, uint64_t image,
                   uint64_t w, uint64_t h, uint64_t pitch)
{
    FFVKHWHostCopy *j=ff_vkhwh_job(key);
    VkImageSubresourceLayers sub = { .layerCount=1, .aspectMask=ff_vk_aspect_flag(j->hw, (int)plane) };
    VkExtent3D extent = { w,h,1 };
    if (upload) {
        VkMemoryToImageCopyEXT region = { .sType=VK_STRUCTURE_TYPE_MEMORY_TO_IMAGE_COPY_EXT,
            .pHostPointer=j->sw->data[plane], .memoryRowLength=(uint32_t)pitch, .imageSubresource=sub, .imageExtent=extent };
        VkCopyMemoryToImageInfoEXT copy = { .sType=VK_STRUCTURE_TYPE_COPY_MEMORY_TO_IMAGE_INFO_EXT,
            .dstImage=j->frame->img[image], .dstImageLayout=j->frame->layout[image], .regionCount=1, .pRegions=&region };
        j->device->vkctx.vkfn.CopyMemoryToImageEXT(j->device->p.act_dev,&copy);
    } else {
        VkImageToMemoryCopyEXT region = { .sType=VK_STRUCTURE_TYPE_IMAGE_TO_MEMORY_COPY_EXT,
            .pHostPointer=j->sw->data[plane], .memoryRowLength=(uint32_t)pitch, .imageSubresource=sub, .imageExtent=extent };
        VkCopyImageToMemoryInfoEXT copy = { .sType=VK_STRUCTURE_TYPE_COPY_IMAGE_TO_MEMORY_INFO_EXT,
            .srcImage=j->frame->img[image], .srcImageLayout=j->frame->layout[image], .regionCount=1, .pRegions=&region };
        j->device->vkctx.vkfn.CopyImageToMemoryEXT(j->device->p.act_dev,&copy);
    }
    return true;
}
static int vulkan_transfer_host(AVHWFramesContext *fc, AVFrame *hw, AVFrame *sw, int upload)
{
    FFVKHWHostCopy j = { .fc=fc, .device=fc->device_ctx->hwctx, .hw=hw, .sw=sw,
        .frame=(AVVkFrame *)hw->data[0], .desc=av_pix_fmt_desc_get(sw->format) };
    uint64_t ret;
    av_assert0(vive_vkhwh_copy((uintptr_t)&j,(unsigned)upload,&ret)); return (int)ret;
}
