/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwsync_api.h>
#define VKS_WORD(x) ((uint64_t)(uintptr_t)(x))

typedef struct FFVKHWSJob {
    AVHWFramesContext *frames;
    FFVkExecPool *pool;
    AVVkFrame *frame;
    union {
        VkHostImageLayoutTransitionInfoEXT host[AV_NUM_DATA_POINTERS];
        struct {
            FFVkExecContext *exec;
            VkCommandBuffer cmd;
            AVBufferRef owner;
            AVFrame image;
            VkImageMemoryBarrier2 barriers[AV_NUM_DATA_POINTERS];
            int count;
        } command;
    };
} FFVKHWSJob;
static FFVKHWSJob *ff_vkhws_job(uint64_t j) { return (FFVKHWSJob *)(uintptr_t)j; }
static VulkanDevicePriv *ff_vkhws_device(FFVKHWSJob *j) { return j->frames->device_ctx->hwctx; }

bool ff_vkhws_chroma(uint64_t fmt, uint64_t *rgb, uint64_t *planar, uint64_t *sx, uint64_t *sy)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get((enum AVPixelFormat)fmt);
    *rgb = !!(d->flags & AV_PIX_FMT_FLAG_RGB); *planar = !!(d->flags & AV_PIX_FMT_FLAG_PLANAR);
    *sx = d->log2_chroma_w; *sy = d->log2_chroma_h; return true;
}
static inline void get_plane_wh(uint32_t *w, uint32_t *h, enum AVPixelFormat fmt,
                                int frame_w, int frame_h, int plane)
{
    uint64_t width, height;
    av_assert0(vive_vkhws_extent((unsigned)fmt, (int64_t)frame_w, (int64_t)frame_h, (unsigned)plane,
                                &width, &height)); *w = width; *h = height;
}
bool ff_vkhws_image_usage(uint64_t key, uint64_t *host)
{
    const AVVulkanFramesContext *vk = ff_vkhws_job(key)->frames->hwctx;
    *host = !!(vk->usage & VK_IMAGE_USAGE_HOST_TRANSFER_BIT_EXT); return true;
}
bool ff_vkhws_attributes(uint64_t layout_kind, uint64_t access_kind, uint64_t *layout, uint64_t *access)
{
    static const VkImageLayout layouts[] = {
        VK_IMAGE_LAYOUT_GENERAL, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, VK_IMAGE_LAYOUT_VIDEO_DECODE_DST_KHR,
        VK_IMAGE_LAYOUT_VIDEO_DECODE_DPB_KHR, VK_IMAGE_LAYOUT_VIDEO_ENCODE_DPB_KHR,
    };
    static const VkAccessFlags2 accesses[] = {
        VK_ACCESS_TRANSFER_WRITE_BIT, VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
        VK_ACCESS_MEMORY_READ_BIT | VK_ACCESS_MEMORY_WRITE_BIT,
    };
    *layout = layouts[layout_kind]; *access = accesses[access_kind]; return true;
}
bool ff_vkhws_host_layout_count(uint64_t key, uint64_t *count)
{
    *count = ff_vkhws_device(ff_vkhws_job(key))->vkctx.host_image_props.copyDstLayoutCount; return true;
}
bool ff_vkhws_host_layout(uint64_t key, uint64_t i, uint64_t *layout)
{
    *layout = ff_vkhws_device(ff_vkhws_job(key))->vkctx.host_image_props.pCopyDstLayouts[i]; return true;
}
bool ff_vkhws_image_count(uint64_t key, uint64_t *n) { *n = ff_vk_count_images(ff_vkhws_job(key)->frame); return true; }
static VkHostImageLayoutTransitionInfoEXT ff_vkhws_transition_info(AVVkFrame *frame, unsigned image,
                                                                 VkImageLayout layout)
{
    VkHostImageLayoutTransitionInfoEXT entry = {
        .sType=VK_STRUCTURE_TYPE_HOST_IMAGE_LAYOUT_TRANSITION_INFO_EXT, .image=frame->img[image],
        .oldLayout=frame->layout[image], .newLayout=layout,
        .subresourceRange={ .aspectMask=VK_IMAGE_ASPECT_COLOR_BIT, .layerCount=1, .levelCount=1 },
    };
    frame->layout[image] = layout;
    return entry;
}
bool ff_vkhws_transition_record(uint64_t key, uint64_t i, uint64_t layout)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    j->host[i] = ff_vkhws_transition_info(j->frame, i, (VkImageLayout)layout); return true;
}
bool ff_vkhws_transition(uint64_t key, uint64_t n, uint64_t *status)
{
    FFVKHWSJob *j = ff_vkhws_job(key); VulkanDevicePriv *d = ff_vkhws_device(j);
    *status = (int64_t)d->vkctx.vkfn.TransitionImageLayoutEXT(d->vkctx.hwctx->act_dev, n, j->host); return true;
}
bool ff_vkhws_log_error(uint64_t key, uint64_t status)
{
    av_log(ff_vkhws_job(key)->frames, AV_LOG_ERROR, "Unable to prepare frame: %s\n", ff_vk_ret2str((VkResult)status));
    return true;
}
bool ff_vkhws_families(uint64_t key, uint64_t *count, uint64_t *first, uint64_t *ignored)
{
    const VulkanDevicePriv *d = ff_vkhws_device(ff_vkhws_job(key));
    *count = d->nb_img_qfs; *first = d->img_qfs[0]; *ignored = VK_QUEUE_FAMILY_IGNORED; return true;
}
bool ff_vkhws_acquire(uint64_t key)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    j->command.owner = (AVBufferRef){ .data=(uint8_t *)j->frames };
    j->command.image = (AVFrame){ .data[0]=(uint8_t *)j->frame, .hw_frames_ctx=&j->command.owner };
    j->command.count = 0;
    j->command.exec = ff_vk_exec_get(&ff_vkhws_device(j)->vkctx, j->pool);
    j->command.cmd = j->command.exec->buf; return true;
}
bool ff_vkhws_begin(uint64_t key)
{
    FFVKHWSJob *j=ff_vkhws_job(key); ff_vk_exec_start(&ff_vkhws_device(j)->vkctx, j->command.exec); return true;
}
bool ff_vkhws_add_dependency(uint64_t key, uint64_t *status)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    *status = (int64_t)ff_vk_exec_add_dep_frame(&ff_vkhws_device(j)->vkctx, j->command.exec, &j->command.image,
                                               VK_PIPELINE_STAGE_2_NONE, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT);
    return true;
}
bool ff_vkhws_barrier(uint64_t key, uint64_t access, uint64_t layout, uint64_t family)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    ff_vk_frame_barrier(&ff_vkhws_device(j)->vkctx, j->command.exec, &j->command.image,
                        j->command.barriers, &j->command.count, VK_PIPELINE_STAGE_2_NONE,
                        VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, access, (VkImageLayout)layout, family);
    return true;
}
bool ff_vkhws_record_barrier(uint64_t key)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    ff_vkhws_device(j)->vkctx.vkfn.CmdPipelineBarrier2(j->command.cmd, &(VkDependencyInfo){
        .sType=VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .pImageMemoryBarriers=j->command.barriers,
        .imageMemoryBarrierCount=j->command.count,
    }); return true;
}
bool ff_vkhws_submit(uint64_t key, uint64_t *status)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    *status = (int64_t)ff_vk_exec_submit(&ff_vkhws_device(j)->vkctx, j->command.exec); return true;
}
bool ff_vkhws_discard(uint64_t key)
{
    FFVKHWSJob *j = ff_vkhws_job(key);
    ff_vk_exec_discard_deps(&ff_vkhws_device(j)->vkctx, j->command.exec); return true;
}
static int prepare_frame(AVHWFramesContext *hwfc, FFVkExecPool *pool, AVVkFrame *frame, enum PrepMode mode)
{
    FFVKHWSJob j;
    uint64_t status;
    j.frames=hwfc; j.pool=pool; j.frame=frame;
    av_assert0(vive_vkhws_prepare(VKS_WORD(&j), mode, AVERROR(ENOTSUP), AVERROR_EXTERNAL, &status));
    return (int)status;
}
#undef VKS_WORD
