/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include "config.h"
#include "libavutil/vulkan.h"

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); abort(); } } while (0)
static void number(uint64_t n) { REQUIRE(fwrite(&n,sizeof(n),1,stdout) == 1); }
static int failure;
static FFVkExecContext executor;
static AVHWFramesContext *context;
static AVVkFrame *picture;
static FFVkExecPool *pool;
static FFVkExecContext *get(FFVulkanContext *s, FFVkExecPool *p) { REQUIRE(p == pool); number(10); return &executor; }
static int begin(FFVulkanContext *s, FFVkExecContext *e) { REQUIRE(e == &executor); number(11); return 0; }
static int add(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f, VkPipelineStageFlagBits2 wait, VkPipelineStageFlagBits2 signal)
{
    REQUIRE(e == &executor && f->hw_frames_ctx->data == (uint8_t *)context && f->data[0] == (uint8_t *)picture);
    number(12); number(wait); number(signal); return failure == 1 ? AVERROR(ENOMEM) : 0;
}
static void barrier(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f, VkImageMemoryBarrier2 *bar, int *n,
                    VkPipelineStageFlags2 src, VkPipelineStageFlags2 dst, VkAccessFlagBits2 access,
                    VkImageLayout layout, uint32_t family)
{
    REQUIRE(e == &executor && !*n && f->data[0] == (uint8_t *)picture);
    number(13); number(src); number(dst); number(access); number(layout); number(family);
    *n=1; bar[0]=(VkImageMemoryBarrier2){ .sType=VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .image=picture->img[0] };
}
static VKAPI_ATTR void VKAPI_CALL record(VkCommandBuffer cmd, const VkDependencyInfo *d)
{
    REQUIRE(cmd == executor.buf && d->sType == VK_STRUCTURE_TYPE_DEPENDENCY_INFO && d->imageMemoryBarrierCount == 1);
    REQUIRE(d->pImageMemoryBarriers[0].image == picture->img[0]); number(14);
}
static int submit(FFVulkanContext *s, FFVkExecContext *e) { REQUIRE(e == &executor); number(15); return failure == 2 ? AVERROR(EIO) : 0; }
static void discard(FFVulkanContext *s, FFVkExecContext *e) { REQUIRE(e == &executor); number(16); }
static VKAPI_ATTR VkResult VKAPI_CALL transition(VkDevice dev, uint32_t n, const VkHostImageLayoutTransitionInfoEXT *changes)
{
    number(17); number(n);
    for (uint32_t i=0;i<n;i++) {
        REQUIRE(changes[i].sType == VK_STRUCTURE_TYPE_HOST_IMAGE_LAYOUT_TRANSITION_INFO_EXT);
        REQUIRE(changes[i].image == picture->img[i] && changes[i].newLayout == picture->layout[i]);
        number(changes[i].oldLayout); number(changes[i].newLayout); number(changes[i].subresourceRange.aspectMask);
        number(changes[i].subresourceRange.layerCount); number(changes[i].subresourceRange.levelCount);
    }
    return failure == 3 ? VK_ERROR_DEVICE_LOST : VK_SUCCESS;
}
#define ff_vk_exec_get get
#define ff_vk_exec_start begin
#define ff_vk_exec_add_dep_frame add
#define ff_vk_frame_barrier barrier
#define ff_vk_exec_submit submit
#define ff_vk_exec_discard_deps discard
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE

int main(void)
{
    VulkanDevicePriv dev = {0};
    AVHWDeviceContext hc = { .hwctx=&dev };
    AVVulkanFramesContext vk_frames = {0};
    AVHWFramesContext fc = { .device_ctx=&hc, .hwctx=&vk_frames };
    AVVkFrame f = {0}; FFVkExecPool ectx={0};
    VkImageLayout layouts[] = { VK_IMAGE_LAYOUT_GENERAL, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL,
                                VK_IMAGE_LAYOUT_VIDEO_DECODE_DST_KHR, VK_IMAGE_LAYOUT_VIDEO_DECODE_DPB_KHR,
                                VK_IMAGE_LAYOUT_VIDEO_ENCODE_DPB_KHR };
    dev.vkctx.hwctx = &dev.p; dev.vkctx.vkfn.CmdPipelineBarrier2=record;
    dev.vkctx.vkfn.TransitionImageLayoutEXT=transition; dev.img_qfs[0]=77;
    dev.vkctx.host_image_props.pCopyDstLayouts=layouts;
    executor.buf = (VkCommandBuffer)(uintptr_t)1234; picture=&f; pool=&ectx; context=&fc;
    av_log_set_level(AV_LOG_QUIET);
    unsigned transitions = 0, geometries = 0;
    for (int mode=PREP_MODE_GENERAL; mode<=PREP_MODE_ENCODING_DPB; mode++)
        for (int variants=0;variants<8;variants++) for (int n=0;n<4;n++) for (failure=0;failure<4;failure++) {
            memset(&f,0,sizeof(f));
            for (int i=0;i<n;i++) {
                f.img[i] = (VkImage)(uintptr_t)(i+1); f.layout[i]=VK_IMAGE_LAYOUT_UNDEFINED;
            }
            dev.nb_img_qfs=variants & 1 ? 2 : 1;
            vk_frames.usage=variants & 2 ? VK_IMAGE_USAGE_HOST_TRANSFER_BIT_EXT : VK_IMAGE_USAGE_TRANSFER_DST_BIT;
            dev.vkctx.host_image_props.copyDstLayoutCount=variants & 4 ? FF_ARRAY_ELEMS(layouts) : 0;
            int ret=prepare_frame(&fc,&ectx,&f,mode); number((uint32_t)ret);
            for (int i=0;i<n;i++) number(f.layout[i]);
            transitions++;
        }
    const int sizes[]={ -127, -5, 0, 1, 4, 9, 767, 1920, INT_MAX-2 };
    for (int fmt=AV_PIX_FMT_NONE;fmt<AV_PIX_FMT_NB;fmt++) for (int plane=0;plane<4;plane++) {
        if (!av_pix_fmt_desc_get(fmt) && plane!=0 && plane!=3) continue;
        for (unsigned i=0;i<FF_ARRAY_ELEMS(sizes);i++) {
            uint32_t w,h;
            get_plane_wh(&w,&h,fmt,sizes[i],sizes[(i+1)%FF_ARRAY_ELEMS(sizes)],plane);
            number(w); number(h); geometries++;
        }
    }
    fprintf(stderr,"%u transition schedules and %u plane extents\n",transitions,geometries);
    return 0;
}
