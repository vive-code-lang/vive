/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VKI_PTR(value) ((void *)(uintptr_t)(value))
#define VKI_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))
#define VKI_ARGS VKI_PIXELS, vki_view_families, sizeof(vki_view_families)

typedef struct VkIJob {
    FFVulkanContext *vk;
    FFVkExecContext *exec;
    AVVkFrame *frame;
    AVHWFramesContext *frames;
    AVVulkanFramesContext *vkframes;
    const VkFormat *formats;
    int count, planes;
    VkImageView *out;
    VkImageAspectFlags *aspect;
    enum FFVkShaderRepFormat rep;
} VkIJob;

typedef struct VkIViews {
    int count;
    VkImageView handles[];
} VkIViews;

typedef struct VkIBarrier {
    FFVulkanContext *ctx;
    FFVkExecContext *exec;
    AVFrame *frame;
    VkImageMemoryBarrier2 *bars;
    int *count;
    VkPipelineStageFlags2 src, dst;
    VkAccessFlags2 access;
    VkImageLayout layout;
    uint32_t queue;
} VkIBarrier;

static VkIJob vki_job(FFVulkanContext *s, FFVkExecContext *exec, AVFrame *f,
                      VkImageView *out, VkImageAspectFlags *aspect, enum FFVkShaderRepFormat rep)
{
    AVHWFramesContext *hw = (void *)f->hw_frames_ctx->data;
    AVVkFrame *frame = (void *)f->data[0];
    return (VkIJob){
        .vk = s, .exec = exec, .frame = frame, .frames = hw, .vkframes = hw->hwctx,
        .formats = av_vkfmt_from_pixfmt(hw->sw_format), .count = ff_vk_count_images(frame),
        .planes = av_pix_fmt_count_planes(hw->sw_format), .out = out, .aspect = aspect, .rep = rep,
    };
}
static void vki_destroy(void *ctx, uint8_t *data)
{
    av_assert0(vive_vkimg_dispose(VKI_WORD(ctx), VKI_WORD(data)));
}
int ff_vk_create_imageview(FFVulkanContext *s, VkImageView *out, VkImageAspectFlags *aspect,
                           AVFrame *f, int i, enum FFVkShaderRepFormat rep)
{
    VkIJob job = vki_job(s, NULL, f, out, aspect, rep); uint64_t result;
    av_assert0(vive_vkimg_one(VKI_WORD(&job), i, VKI_ARGS, &result)); return (int)result;
}
int ff_vk_create_imageviews(FFVulkanContext *s, FFVkExecContext *exec, VkImageView views[AV_NUM_DATA_POINTERS],
                            AVFrame *f, enum FFVkShaderRepFormat rep)
{
    VkIJob job = vki_job(s, exec, f, views, NULL, rep); uint64_t result;
    av_assert0(vive_vkimg_many(VKI_WORD(&job), VKI_ARGS, &result)); return (int)result;
}
void ff_vk_frame_barrier(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f, VkImageMemoryBarrier2 *bars,
                         int *count, VkPipelineStageFlags2 src, VkPipelineStageFlags2 dst,
                         VkAccessFlagBits2 access, VkImageLayout layout, uint32_t queue)
{
    VkIBarrier job = { s, e, f, bars, count, src, dst, access, layout, queue };
    av_assert0(vive_vkimg_barrier(VKI_WORD(&job)));
}

bool ff_vki_shape(uint64_t job, uint64_t *images, uint64_t *planes, uint64_t *source, uint64_t *rep, uint64_t *usage)
{
    VkIJob *j = VKI_PTR(job);
    *images = j->count; *planes = j->planes; *source = j->frames->sw_format;
    *rep = j->rep; *usage = j->vkframes->usage;
    return true;
}
bool ff_vki_physical(uint64_t job, uint64_t plane, uint64_t *format)
{
    VkIJob *j = VKI_PTR(job);
    *format = j->formats[plane];
    return true;
}
bool ff_vki_constants(uint64_t *color, uint64_t *first, uint64_t *excluded, uint64_t *invalid, uint64_t *external, uint64_t *nomem)
{
    *color = VK_IMAGE_ASPECT_COLOR_BIT; *first = VK_IMAGE_ASPECT_PLANE_0_BIT;
    *excluded = VK_IMAGE_USAGE_VIDEO_ENCODE_SRC_BIT_KHR | VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR;
    *invalid = (int64_t)AVERROR(EINVAL); *external = (int64_t)AVERROR_EXTERNAL; *nomem = (int64_t)AVERROR(ENOMEM);
    return true;
}
bool ff_vki_create(uint64_t job, uint64_t slot, uint64_t image, uint64_t format, uint64_t aspect, uint64_t usage, uint64_t *vk)
{
    VkIJob *j = VKI_PTR(job);
    const VkImageViewUsageCreateInfo usage_info = { .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_USAGE_CREATE_INFO, .usage = usage };
    const VkImageViewCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .pNext = &usage_info,
        .image = j->frame->img[image], .viewType = VK_IMAGE_VIEW_TYPE_2D, .format = format,
        .components = ff_comp_identity_map,
        .subresourceRange = { .aspectMask = aspect, .levelCount = 1, .layerCount = 1 },
    };
    *vk = (int64_t)j->vk->vkfn.CreateImageView(j->vk->hwctx->act_dev, &info, j->vk->hwctx->alloc, VKI_PTR(slot));
    return true;
}
bool ff_vki_bad_format(uint64_t job, uint64_t fmt)
{
    VkIJob *j = VKI_PTR(job);
    av_log(j->vk, AV_LOG_ERROR, "Unable to find a compatible representation of format %i and mode %i\n", (int)fmt, j->rep);
    return true;
}
bool ff_vki_driver_error(uint64_t job, uint64_t vk)
{
    VkIJob *j = VKI_PTR(job);
    av_log(j->vk, AV_LOG_ERROR, "Failed to create imageview: %s\n", ff_vk_ret2str((VkResult)vk));
    return true;
}
bool ff_vki_output(uint64_t job, uint64_t *handle)
{
    VkIJob *j = VKI_PTR(job);
    *handle = VKI_WORD(j->out);
    return true;
}
bool ff_vki_publish_aspect(uint64_t job, uint64_t flags)
{
    VkIJob *j = VKI_PTR(job);
    *j->aspect = flags;
    return true;
}
bool ff_vki_reserve(uint64_t count, uint64_t *owner)
{
    *owner = VKI_WORD(av_mallocz(sizeof(VkIViews) + count * sizeof(VkImageView)));
    return true;
}
bool ff_vki_handle_at(uint64_t owner, uint64_t at, uint64_t *slot)
{
    *slot = VKI_WORD(&((VkIViews *)VKI_PTR(owner))->handles[at]);
    return true;
}
bool ff_vki_record_count(uint64_t owner, uint64_t count)
{
    ((VkIViews *)VKI_PTR(owner))->count = count;
    return true;
}
bool ff_vki_owned_count(uint64_t owner, uint64_t *count)
{
    *count = ((VkIViews *)VKI_PTR(owner))->count;
    return true;
}
bool ff_vki_destroy_view(uint64_t ctx, uint64_t owner, uint64_t at)
{
    FFVulkanContext *s = VKI_PTR(ctx);
    s->vkfn.DestroyImageView(s->hwctx->act_dev, ((VkIViews *)VKI_PTR(owner))->handles[at], s->hwctx->alloc);
    return true;
}
bool ff_vki_free_views(uint64_t owner)
{
    av_free(VKI_PTR(owner));
    return true;
}
bool ff_vki_context(uint64_t job, uint64_t *ctx)
{
    VkIJob *j = VKI_PTR(job);
    *ctx = VKI_WORD(j->vk);
    return true;
}
bool ff_vki_wrap(uint64_t job, uint64_t owner, uint64_t count, uint64_t *buffer)
{
    VkIJob *j = VKI_PTR(job);
    *buffer = VKI_WORD(av_buffer_create(VKI_PTR(owner), sizeof(VkIViews) + count * sizeof(VkImageView),
                                      vki_destroy, j->vk, 0));
    return true;
}
bool ff_vki_add_dep(uint64_t job, uint64_t buffer, uint64_t *status)
{
    VkIJob *j = VKI_PTR(job);
    AVBufferRef *ref = VKI_PTR(buffer);
    *status = (int64_t)ff_vk_exec_add_dep_buf(j->vk, j->exec, &ref, 1, 0);
    return true;
}
bool ff_vki_unref(uint64_t buffer)
{
    AVBufferRef *ref = VKI_PTR(buffer);
    av_buffer_unref(&ref);
    return true;
}
bool ff_vki_publish(uint64_t job, uint64_t owner, uint64_t count)
{
    VkIJob *j = VKI_PTR(job);
    memcpy(j->out, ((VkIViews *)VKI_PTR(owner))->handles, count * sizeof(*j->out));
    return true;
}
bool ff_vki_barrier_shape(uint64_t job, uint64_t *key, uint64_t *deps, uint64_t *images, uint64_t *start)
{
    VkIBarrier *bar = VKI_PTR(job);
    *key = VKI_WORD(bar->frame->data[0]); *deps = bar->exec->nb_frame_deps;
    *images = ff_vk_count_images((AVVkFrame *)bar->frame->data[0]); *start = *bar->count;
    return true;
}
bool ff_vki_dependency(uint64_t job, uint64_t index, uint64_t *key, uint64_t *changed)
{
    VkIBarrier *bar = VKI_PTR(job);
    *key = VKI_WORD(bar->exec->frame_deps[index]->data[0]); *changed = bar->exec->frame_update[index];
    return true;
}
bool ff_vki_from_dep(uint64_t job, uint64_t index, uint64_t *access, uint64_t *layout, uint64_t *family)
{
    VkIBarrier *bar = VKI_PTR(job);
    *access = bar->exec->access_dst[index]; *layout = bar->exec->layout_dst[index];
    *family = bar->exec->queue_family_dst[index];
    return true;
}
bool ff_vki_from_image(uint64_t job, uint64_t index, uint64_t *access, uint64_t *layout, uint64_t *family)
{
    VkIBarrier *bar = VKI_PTR(job);
    AVVkFrame *f = (void *)bar->frame->data[0];
    *access = f->access[index]; *layout = f->layout[0]; *family = f->queue_family[0];
    return true;
}
bool ff_vki_put_barrier(uint64_t job, uint64_t position, uint64_t index, uint64_t access, uint64_t layout, uint64_t family)
{
    VkIBarrier *bar = VKI_PTR(job);
    AVVkFrame *f = (void *)bar->frame->data[0];
    bar->bars[position] = (VkImageMemoryBarrier2){
        .sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2,
        .srcStageMask = bar->src, .dstStageMask = bar->dst,
        .srcAccessMask = access, .dstAccessMask = bar->access,
        .oldLayout = layout, .newLayout = bar->layout,
        .srcQueueFamilyIndex = family, .dstQueueFamilyIndex = bar->queue, .image = f->img[index],
        .subresourceRange = { .aspectMask = VK_IMAGE_ASPECT_COLOR_BIT, .layerCount = 1, .levelCount = 1 },
    };
    *bar->count = position + 1;
    return true;
}
bool ff_vki_remember(uint64_t job, uint64_t start)
{
    VkIBarrier *bar = VKI_PTR(job);
    ff_vk_exec_update_frame(bar->ctx, bar->exec, bar->frame, &bar->bars[start], NULL);
    return true;
}
