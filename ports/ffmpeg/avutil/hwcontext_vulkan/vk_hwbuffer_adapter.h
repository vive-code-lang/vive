/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vk_hwbuffer_api.h>
typedef struct FFVKHWBufferCopy {
    AVHWFramesContext *fc;
    AVFrame *hw, *sw;
    AVVkFrame *frame;
    const AVPixFmtDescriptor *desc;
    VulkanFramesPriv *pool;
    VulkanDevicePriv *device;
    int upload;
    AVBufferRef *buffers[AV_NUM_DATA_POINTERS];
    VkBufferImageCopy regions[AV_NUM_DATA_POINTERS];
    VkImageMemoryBarrier2 barriers[AV_NUM_DATA_POINTERS];
    int nbarriers;
    FFVkExecContext *exec;
    VkCommandBuffer command;
} FFVKHWBufferCopy;
static FFVKHWBufferCopy *ff_vkhwb_job(uint64_t key) { return (FFVKHWBufferCopy *)(uintptr_t)key; }
static VkBufferUsageFlags ff_vkhwb_usage(FFVKHWBufferCopy *j)
{
    return j->upload ? VK_BUFFER_USAGE_TRANSFER_SRC_BIT : VK_BUFFER_USAGE_TRANSFER_DST_BIT;
}
bool ff_vkhwb_description(uint64_t key, uint64_t *fmt, uint64_t *none, uint64_t *entry, uint64_t *planes, uint64_t *images)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    int n=av_pix_fmt_count_planes(j->sw->format);
    *fmt=(int64_t)j->sw->format; *none=(int64_t)AV_PIX_FMT_NONE; *entry=(uintptr_t)av_vkfmt_from_pixfmt(j->sw->format);
    *planes=n<0 ? 0 : n; *images=ff_vk_count_images(j->frame); return true;
}
bool ff_vkhwb_dimensions(uint64_t key, uint64_t *w, uint64_t *h, uint64_t *mw, uint64_t *mh)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *w=(int64_t)j->sw->width; *h=(int64_t)j->sw->height; *mw=(int64_t)j->fc->width; *mh=(int64_t)j->fc->height;
    return true;
}
bool ff_vkhwb_policy(uint64_t key, uint64_t *host, uint64_t *nvidia, uint64_t *external_memory, uint64_t *avoid)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *host=!!(j->pool->p.usage & VK_IMAGE_USAGE_HOST_TRANSFER_BIT_EXT);
    *nvidia=j->device->dprops.driverID == VK_DRIVER_ID_NVIDIA_PROPRIETARY;
    *external_memory=!!(j->device->vkctx.extensions & FF_VK_EXT_EXTERNAL_HOST_MEMORY);
    *avoid=!!j->device->avoid_host_import; return true;
}
bool ff_vkhwb_host_copy(uint64_t key, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)vulkan_transfer_host(j->fc,j->hw,j->sw,j->upload); return true;
}
bool ff_vkhwb_log_format(uint64_t key)
{
    av_log(ff_vkhwb_job(key)->fc,AV_LOG_ERROR,"Unsupported software frame pixel format!\n"); return true;
}
bool ff_vkhwb_measure(uint64_t key, uint64_t i, uint64_t *w, uint64_t *h, uint64_t *stride)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); uint32_t width,height;
    get_plane_wh(&width,&height,j->sw->format,j->sw->width,j->sw->height,(int)i);
    *w=width; *h=height; *stride=(int64_t)j->sw->linesize[i]; return true;
}
bool ff_vkhwb_region(uint64_t key, uint64_t i, uint64_t offset, uint64_t stride, uint64_t w, uint64_t h)
{
    ff_vkhwb_job(key)->regions[i]=(VkBufferImageCopy){ .bufferOffset=offset,.bufferRowLength=stride,.bufferImageHeight=h,
        .imageSubresource.layerCount=1,.imageExtent={w,h,1} }; return true;
}
bool ff_vkhwb_alignment(uint64_t key, uint64_t *pitch, uint64_t *offset)
{
    const VkPhysicalDeviceLimits *l=&ff_vkhwb_job(key)->device->props.properties.limits;
    *pitch=l->optimalBufferCopyRowPitchAlignment; *offset=l->optimalBufferCopyOffsetAlignment; return true;
}
bool ff_vkhwb_pooled(uint64_t key, uint64_t n, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)ff_vk_get_pooled_buffer(&j->device->vkctx,&j->pool->tmp,&j->buffers[0],ff_vkhwb_usage(j),
            NULL,n,VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | j->device->vkctx.host_cached_flag); return true;
}
bool ff_vkhwb_buffer_count_limit(uint64_t *n) { *n=AV_NUM_DATA_POINTERS; return true; }
bool ff_vkhwb_buffer_at(uint64_t key, uint64_t i, uint64_t *out)
{
    *out=(uintptr_t)ff_vkhwb_job(key)->sw->buf[i]; return true;
}
bool ff_vkhwb_import(uint64_t key, uint64_t i, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)ff_vk_host_map_buffer(&j->device->vkctx,&j->buffers[i],j->sw->data[i],j->sw->buf[i],ff_vkhwb_usage(j));
    return true;
}
bool ff_vkhwb_offset(uint64_t key, uint64_t buffer, uint64_t plane, uint64_t origin, uint64_t *offset)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); FFVkBuffer *v=(FFVkBuffer *)j->buffers[buffer]->data;
    *offset=v->virtual_offset+(uintptr_t)j->sw->data[plane]-(uintptr_t)j->sw->data[origin]; return true;
}
bool ff_vkhwb_set_offset(uint64_t key, uint64_t i, uint64_t offset)
{
    ff_vkhwb_job(key)->regions[i].bufferOffset=offset; return true;
}
bool ff_vkhwb_release(uint64_t key, uint64_t i) { av_buffer_unref(&ff_vkhwb_job(key)->buffers[i]); return true; }
bool ff_vkhwb_cpu_plane(uint64_t key, uint64_t i, uint64_t upload)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); FFVkBuffer *vk=(FFVkBuffer *)j->buffers[0]->data;
    const VkBufferImageCopy *r=&j->regions[i]; uint8_t *mapped=vk->mapped_mem+r->bufferOffset;
    uint8_t *sw=j->sw->data[i]; int stride=j->sw->linesize[i];
    if (upload) av_image_copy_plane(mapped,r->bufferRowLength,sw,stride,stride,r->imageExtent.height);
    else av_image_copy_plane(sw,stride,mapped,r->bufferRowLength,stride,r->imageExtent.height);
    return true;
}
bool ff_vkhwb_flush(uint64_t key, uint64_t upload, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); FFVkBuffer *vk=(FFVkBuffer *)j->buffers[0]->data;
    *status=(int64_t)ff_vk_flush_buffer(&j->device->vkctx,vk,0,VK_WHOLE_SIZE,(int)upload); return true;
}
bool ff_vkhwb_log_flush(uint64_t key, uint64_t upload, uint64_t status)
{
    AVHWFramesContext *fc=ff_vkhwb_job(key)->fc;
    if (upload) av_log(fc,AV_LOG_ERROR,"Failed to flush buffer data: %s\n",av_err2str((int)status));
    else av_log(fc,AV_LOG_ERROR,"Failed to invalidate buffer data: %s\n",av_err2str((int)status));
    return true;
}
bool ff_vkhwb_acquire(uint64_t key)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    j->exec=ff_vk_exec_get(&j->device->vkctx,&j->pool->upload_exec); j->command=j->exec->buf; return true;
}
bool ff_vkhwb_begin(uint64_t key)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); ff_vk_exec_start(&j->device->vkctx,j->exec); return true;
}
bool ff_vkhwb_add_frame(uint64_t key, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)ff_vk_exec_add_dep_frame(&j->device->vkctx,j->exec,j->hw,
                VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_2_TRANSFER_BIT); return true;
}
bool ff_vkhwb_add_software(uint64_t key, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)ff_vk_exec_add_dep_sw_frame(&j->device->vkctx,j->exec,j->sw); return true;
}
bool ff_vkhwb_add_buffers(uint64_t key, uint64_t n, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    *status=(int64_t)ff_vk_exec_add_dep_buf(&j->device->vkctx,j->exec,j->buffers,(int)n,1); return true;
}
bool ff_vkhwb_barrier(uint64_t key, uint64_t upload)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    ff_vk_frame_barrier(&j->device->vkctx,j->exec,j->hw,j->barriers,&j->nbarriers,
                        VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_2_TRANSFER_BIT_KHR,
                        upload ? VK_ACCESS_TRANSFER_WRITE_BIT : VK_ACCESS_TRANSFER_READ_BIT,
                        upload ? VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL : VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
                        j->device->nb_img_qfs > 1 ? VK_QUEUE_FAMILY_IGNORED : j->device->img_qfs[0]); return true;
}
bool ff_vkhwb_record_barrier(uint64_t key)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key);
    j->device->vkctx.vkfn.CmdPipelineBarrier2(j->command,&(VkDependencyInfo){
        .sType=VK_STRUCTURE_TYPE_DEPENDENCY_INFO,.pImageMemoryBarriers=j->barriers,.imageMemoryBarrierCount=j->nbarriers,
    }); return true;
}
bool ff_vkhwb_pitch(uint64_t key, uint64_t i, uint64_t *pitch, uint64_t *step)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); *pitch=j->regions[i].bufferRowLength; *step=j->desc->comp[i].step; return true;
}
bool ff_vkhwb_command_plane(uint64_t key, uint64_t upload, uint64_t plane, uint64_t b, uint64_t image, uint64_t pixels)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); FFVkBuffer *vk=(FFVkBuffer *)j->buffers[b]->data;
    VkBufferImageCopy region=j->regions[plane];
    region.bufferRowLength=pixels; region.imageSubresource.aspectMask=ff_vk_aspect_flag(j->hw,(int)plane);
    if (upload)
        j->device->vkctx.vkfn.CmdCopyBufferToImage(j->command,vk->buf,j->frame->img[image],j->barriers[image].newLayout,1,&region);
    else
        j->device->vkctx.vkfn.CmdCopyImageToBuffer(j->command,j->frame->img[image],j->barriers[image].newLayout,vk->buf,1,&region);
    return true;
}
bool ff_vkhwb_submit(uint64_t key, uint64_t *status)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); *status=(int64_t)ff_vk_exec_submit(&j->device->vkctx,j->exec); return true;
}
bool ff_vkhwb_wait(uint64_t key)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); ff_vk_exec_wait(&j->device->vkctx,j->exec); return true;
}
bool ff_vkhwb_discard(uint64_t key)
{
    FFVKHWBufferCopy *j=ff_vkhwb_job(key); ff_vk_exec_discard_deps(&j->device->vkctx,j->exec); return true;
}
static int vulkan_transfer_frame(AVHWFramesContext *fc, AVFrame *sw, AVFrame *hw, int upload)
{
    FFVKHWBufferCopy j={ .fc=fc,.sw=sw,.hw=hw,.frame=(AVVkFrame *)hw->data[0],.pool=fc->hwctx,
                         .device=fc->device_ctx->hwctx,.desc=av_pix_fmt_desc_get(sw->format),.upload=upload };
    uint64_t ret;
    av_assert0(vive_vkhwb_transfer((uintptr_t)&j,(unsigned)upload,AVERROR(EINVAL),AVERROR_PATCHWELCOME,
                                  AVERROR_EXTERNAL,&ret)); return (int)ret;
}
