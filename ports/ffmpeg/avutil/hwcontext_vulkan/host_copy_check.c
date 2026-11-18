/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); abort(); } } while (0)
static void number(uint64_t n) { REQUIRE(fwrite(&n,sizeof(n),1,stdout) == 1); }
static int locked;
static VkResult driver_status;
static uint8_t data[4][512];
static void lock(AVHWFramesContext *fc, AVVkFrame *f) { REQUIRE(!locked); locked=1; number(11); }
static void unlock(AVHWFramesContext *fc, AVVkFrame *f) { REQUIRE(locked); locked=0; number(17); }
static VKAPI_ATTR VkResult VKAPI_CALL wait(VkDevice dev, const VkSemaphoreWaitInfo *info, uint64_t timeout)
{
    REQUIRE(locked && info->sType == VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO && timeout == UINT64_MAX);
    number(12); number(info->semaphoreCount);
    for (unsigned i=0;i<info->semaphoreCount;i++) { number((uintptr_t)info->pSemaphores[i]); number(info->pValues[i]); }
    return driver_status;
}
static VKAPI_ATTR VkResult VKAPI_CALL layouts(VkDevice dev, uint32_t n, const VkHostImageLayoutTransitionInfoEXT *items)
{
    REQUIRE(locked); number(13); number(n);
    for (unsigned i=0;i<n;i++) {
        REQUIRE(items[i].sType == VK_STRUCTURE_TYPE_HOST_IMAGE_LAYOUT_TRANSITION_INFO_EXT);
        number((uintptr_t)items[i].image); number(items[i].oldLayout); number(items[i].newLayout);
        number(items[i].subresourceRange.aspectMask); number(items[i].subresourceRange.layerCount);
    }
    return driver_status;
}
static void region(const void *ptr, VkImage img, VkImageLayout layout, uint32_t pitch, VkImageSubresourceLayers sub, VkExtent3D extent)
{
    int i=0;
    while(i<4 && ptr!=data[i]) i++;
    REQUIRE(i<4 && sub.layerCount==1 && locked);
    number(i); number((uintptr_t)img); number(layout); number(pitch); number(sub.aspectMask);
    number(extent.width); number(extent.height); number(extent.depth);
}
static VKAPI_ATTR VkResult VKAPI_CALL to_image(VkDevice dev, const VkCopyMemoryToImageInfoEXT *info)
{
    REQUIRE(info->sType==VK_STRUCTURE_TYPE_COPY_MEMORY_TO_IMAGE_INFO_EXT && info->regionCount==1);
    const VkMemoryToImageCopyEXT *r=info->pRegions;
    REQUIRE(r->sType==VK_STRUCTURE_TYPE_MEMORY_TO_IMAGE_COPY_EXT);
    number(14); region(r->pHostPointer,info->dstImage,info->dstImageLayout,r->memoryRowLength,r->imageSubresource,r->imageExtent);
    return driver_status;
}
static VKAPI_ATTR VkResult VKAPI_CALL from_image(VkDevice dev, const VkCopyImageToMemoryInfoEXT *info)
{
    REQUIRE(info->sType==VK_STRUCTURE_TYPE_COPY_IMAGE_TO_MEMORY_INFO_EXT && info->regionCount==1);
    const VkImageToMemoryCopyEXT *r=info->pRegions;
    REQUIRE(r->sType==VK_STRUCTURE_TYPE_IMAGE_TO_MEMORY_COPY_EXT);
    number(15); region(r->pHostPointer,info->srcImage,info->srcImageLayout,r->memoryRowLength,r->imageSubresource,r->imageExtent);
    return driver_status;
}
int main(void)
{
    const enum AVPixelFormat formats[]={AV_PIX_FMT_RGBA,AV_PIX_FMT_NV12,AV_PIX_FMT_P010,AV_PIX_FMT_YUV420P,AV_PIX_FMT_GBRAP};
    VkImageLayout accepted[]={VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,VK_IMAGE_LAYOUT_GENERAL};
    VulkanDevicePriv d={0};
    d.vkctx.vkfn.WaitSemaphores=wait; d.vkctx.vkfn.TransitionImageLayoutEXT=layouts;
    d.vkctx.vkfn.CopyMemoryToImageEXT=to_image; d.vkctx.vkfn.CopyImageToMemoryEXT=from_image;
    d.vkctx.host_image_props.pCopySrcLayouts=accepted;
    AVHWDeviceContext dev={.hwctx=&d};
    AVVulkanFramesContext vulkan={.lock_frame=lock,.unlock_frame=unlock};
    AVHWFramesContext fc={.device_ctx=&dev,.hwctx=&vulkan};
    AVBufferRef owner={.data=(uint8_t *)&fc};
    unsigned cases=0;
    for(unsigned p=0;p<FF_ARRAY_ELEMS(formats);p++) for(int n=1;n<=av_pix_fmt_count_planes(formats[p]);n++)
        for(int flags=0;flags<8;flags++) for(int upload=0;upload<2;upload++) {
            AVVkFrame vk={0};
            AVFrame hw={.hw_frames_ctx=&owner,.data[0]=(uint8_t *)&vk};
            AVFrame sw={.format=formats[p],.width=17,.height=13};
            fc.sw_format=formats[p];
            for(int i=0;i<4;i++) {
                sw.data[i]=data[i]; sw.linesize[i]=flags&4 ? -(35+4*i) : 35+4*i;
                if (i>=n) continue;
                vk.img[i]=(VkImage)(uintptr_t)(10+i); vk.sem[i]=(VkSemaphore)(uintptr_t)(30+i);
                vk.sem_value[i]=40+i; vk.layout[i]=(i&1) ? VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL : VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL;
            }
            driver_status=flags&1 ? VK_ERROR_DEVICE_LOST : VK_SUCCESS;
            d.vkctx.host_image_props.copySrcLayoutCount=flags&2 ? FF_ARRAY_ELEMS(accepted) : 0;
            int rc=vulkan_transfer_host(&fc,&hw,&sw,upload); REQUIRE(!rc && !locked);
            number(rc);
            for(int i=0;i<n;i++) number(vk.layout[i]);
            cases++;
        }
    fprintf(stderr,"%u host image copy schedules\n",cases);
    return 0;
}
