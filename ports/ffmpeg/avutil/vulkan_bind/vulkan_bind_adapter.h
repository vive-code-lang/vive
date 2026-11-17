/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vkbind.h"

#define VDK_PTR(type, value) ((type *)(uintptr_t)(value))
#define VDK_ADDR(ptr) ((uint64_t)(uintptr_t)(ptr))
#define VDK_CONTEXT(value) VDK_PTR(FFVulkanContext, value)
#define VDK_SHADER(value) VDK_PTR(FFVulkanShader, value)
#define VDK_EXEC(value) VDK_PTR(FFVkExecContext, value)
#define VDK_POOL(value) VDK_PTR(FFVkExecPool, value)
#define VDK_DATA(value) VDK_PTR(FFVulkanShaderData, value)
#define VDK_JOB(value) VDK_PTR(ViveDescriptorAllocation, value)

typedef struct ViveDescriptorAllocation {
    VkDescriptorPoolSize sizes[FF_VK_MAX_DESCRIPTOR_TYPES];
    VkDescriptorPool pool;
    VkDescriptorSetLayout *layouts;
    VkDescriptorSet *sets;
} ViveDescriptorAllocation;

typedef struct ViveDescriptorPlanes {
    FFVulkanContext *ctx;
    FFVkExecContext *exec;
    FFVulkanShader *shader;
    int set, binding;
    const VkImageView *views;
    VkImageLayout layout;
    VkSampler sampler;
} ViveDescriptorPlanes;

bool ff_vive_vkd_pool_size(uint64_t pool, uint64_t *workers)
{
    *workers = VDK_POOL(pool)->pool_size;
    return true;
}

bool ff_vive_vkd_pool_demand(uint64_t shader, uint64_t i, uint64_t *count)
{
    *count = VDK_SHADER(shader)->desc_pool_size[i].descriptorCount;
    return true;
}

bool ff_vive_vkd_scale_type(uint64_t job, uint64_t shader, uint64_t i, uint64_t count)
{
    VDK_JOB(job)->sizes[i] = (VkDescriptorPoolSize){ VDK_SHADER(shader)->desc_pool_size[i].type, count };
    return true;
}

bool ff_vive_vkd_make_pool(uint64_t ctx, uint64_t job, uint64_t types, uint64_t total, uint64_t *code)
{
    FFVulkanContext *s = VDK_CONTEXT(ctx);
    ViveDescriptorAllocation *a = VDK_JOB(job);
    VkDescriptorPoolCreateInfo info = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = total, .poolSizeCount = types, .pPoolSizes = a->sizes,
    };
    *code = (int64_t)s->vkfn.CreateDescriptorPool(s->hwctx->act_dev, &info, s->hwctx->alloc, &a->pool);
    return true;
}

bool ff_vive_vkd_alloc_layouts(uint64_t job, uint64_t total)
{
    ViveDescriptorAllocation *a = VDK_JOB(job);
    a->layouts = av_malloc_array(total, sizeof(*a->layouts));
    return a->layouts != NULL;
}

bool ff_vive_vkd_set_layout(uint64_t job, uint64_t shader, uint64_t position, uint64_t set)
{
    VDK_JOB(job)->layouts[position] = VDK_SHADER(shader)->desc_layout[set];
    return true;
}

bool ff_vive_vkd_alloc_sets(uint64_t job, uint64_t total)
{
    ViveDescriptorAllocation *a = VDK_JOB(job);
    a->sets = av_malloc_array(total, sizeof(*a->sets));
    return a->sets != NULL;
}

bool ff_vive_vkd_make_sets(uint64_t ctx, uint64_t job, uint64_t total, uint64_t *code)
{
    FFVulkanContext *s = VDK_CONTEXT(ctx);
    ViveDescriptorAllocation *a = VDK_JOB(job);
    VkDescriptorSetAllocateInfo info = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = a->pool, .descriptorSetCount = total, .pSetLayouts = a->layouts,
    };
    *code = (int64_t)s->vkfn.AllocateDescriptorSets(s->hwctx->act_dev, &info, a->sets);
    return true;
}

bool ff_vive_vkd_release_layouts(uint64_t job)
{
    av_free(VDK_JOB(job)->layouts);
    return true;
}

bool ff_vive_vkd_release_sets(uint64_t job)
{
    av_free(VDK_JOB(job)->sets);
    return true;
}

bool ff_vive_vkd_destroy_pool(uint64_t ctx, uint64_t job)
{
    FFVulkanContext *s = VDK_CONTEXT(ctx);
    s->vkfn.DestroyDescriptorPool(s->hwctx->act_dev, VDK_JOB(job)->pool, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkd_publish(uint64_t pool, uint64_t shader, uint64_t job, uint64_t sets)
{
    FFVkExecPool *p = VDK_POOL(pool);
    FFVulkanShaderData *d = &p->reg_shd[p->nb_reg_shd++];
    d->shd = VDK_SHADER(shader);
    d->nb_descriptor_sets = sets;
    d->desc_pool = VDK_JOB(job)->pool;
    d->desc_sets = VDK_JOB(job)->sets;
    return true;
}

bool ff_vive_vkd_diagnostic(uint64_t ctx, uint64_t phase, uint64_t code)
{
    static const char *const messages[] = {
        "Unable to create descriptor pool: %s\n", "Unable to allocate descriptor set: %s\n",
    };
    av_log(VDK_CONTEXT(ctx), AV_LOG_ERROR, messages[phase], ff_vk_ret2str((VkResult)code));
    return true;
}

bool ff_vive_vkd_registrations(uint64_t pool, uint64_t *count)
{
    *count = VDK_POOL(pool)->nb_reg_shd;
    return true;
}

bool ff_vive_vkd_entry(uint64_t pool, uint64_t index, uint64_t *target, uint64_t *owner, uint64_t *sets)
{
    const FFVulkanShaderData *d = &VDK_POOL(pool)->reg_shd[index];
    *target = VDK_ADDR(d);
    *owner = VDK_ADDR(d->shd);
    *sets = d->nb_descriptor_sets;
    return true;
}

bool ff_vive_vkd_push_write(uint64_t ctx, uint64_t e, uint64_t shader, uint64_t set, uint64_t write)
{
    const FFVulkanShader *p = VDK_SHADER(shader);
    VDK_CONTEXT(ctx)->vkfn.CmdPushDescriptorSetKHR(VDK_EXEC(e)->buf, p->bind_point, p->pipeline_layout,
                                                  set, 1, VDK_PTR(VkWriteDescriptorSet, write));
    return true;
}

bool ff_vive_vkd_update(uint64_t ctx, uint64_t found, uint64_t position, uint64_t write)
{
    FFVulkanContext *s = VDK_CONTEXT(ctx);
    VkWriteDescriptorSet *w = VDK_PTR(VkWriteDescriptorSet, write);
    w->dstSet = VDK_DATA(found)->desc_sets[position];
    s->vkfn.UpdateDescriptorSets(s->hwctx->act_dev, 1, w, 0, NULL);
    return true;
}

bool ff_vive_vkd_update_plane(uint64_t job, uint64_t plane)
{
    ViveDescriptorPlanes *p = VDK_PTR(ViveDescriptorPlanes, job);
    ff_vk_shader_update_img(p->ctx, p->exec, p->shader, p->set, p->binding, plane,
                            p->views[plane], p->layout, p->sampler);
    return true;
}

bool ff_vive_vkd_object(uint64_t ctx, uint64_t e, uint64_t shader)
{
    const FFVulkanShader *p = VDK_SHADER(shader);
    VkShaderStageFlagBits stage = p->stage;
    VDK_CONTEXT(ctx)->vkfn.CmdBindShadersEXT(VDK_EXEC(e)->buf, 1, &stage, &p->object);
    return true;
}

bool ff_vive_vkd_pipeline(uint64_t ctx, uint64_t e, uint64_t shader)
{
    const FFVulkanShader *p = VDK_SHADER(shader);
    VDK_CONTEXT(ctx)->vkfn.CmdBindPipeline(VDK_EXEC(e)->buf, p->bind_point, p->pipeline);
    return true;
}

bool ff_vive_vkd_bind_sets(uint64_t ctx, uint64_t e, uint64_t shader, uint64_t found,
                           uint64_t position, uint64_t count)
{
    const FFVulkanShader *p = VDK_SHADER(shader);
    VDK_CONTEXT(ctx)->vkfn.CmdBindDescriptorSets(VDK_EXEC(e)->buf, p->bind_point, p->pipeline_layout,
                                                 0, count, &VDK_DATA(found)->desc_sets[position], 0, NULL);
    return true;
}

bool ff_vive_vkd_push_constants(uint64_t ctx, uint64_t e, uint64_t shader, uint64_t stage,
                                uint64_t at, uint64_t size, uint64_t data)
{
    VDK_CONTEXT(ctx)->vkfn.CmdPushConstants(VDK_EXEC(e)->buf, VDK_SHADER(shader)->pipeline_layout,
                                            stage, at, size, VDK_PTR(const void, data));
    return true;
}

int ff_vk_shader_register_exec(FFVulkanContext *s, FFVkExecPool *p, FFVulkanShader *sh)
{
    ViveDescriptorAllocation a = { 0 };
    uint64_t rc;
    av_assert0(vive_vkbind_register(VDK_ADDR(s), VDK_ADDR(p), VDK_ADDR(sh), VDK_ADDR(&a),
                                    sh->nb_descriptor_sets, sh->nb_desc_pool_size, sh->use_push,
                                    FF_ARRAY_ELEMS(p->reg_shd), AVERROR(ENOMEM), AVERROR_EXTERNAL, AVERROR(ENOSPC), &rc));
    return (int)rc;
}

static int vkd_write(FFVulkanContext *s, FFVkExecContext *e, FFVulkanShader *sh, int set,
                     int binding, int element, const VkDescriptorImageInfo *image, const VkDescriptorBufferInfo *buf)
{
    VkWriteDescriptorSet w = {
        .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstBinding = binding,
        .dstArrayElement = element, .descriptorCount = 1, .descriptorType = sh->desc_set[set].binding[binding].descriptorType,
        .pImageInfo = image, .pBufferInfo = buf,
    };
    uint64_t rc;
    av_assert0(vive_vkbind_write(VDK_ADDR(s), VDK_ADDR(e), VDK_ADDR(sh), VDK_ADDR(e->parent),
                                 e->idx, e->parent->pool_size, set, sh->desc_set[set].singular, sh->use_push,
                                 VDK_ADDR(&w), AVERROR(EINVAL), &rc));
    return (int)rc;
}

int ff_vk_shader_update_img(FFVulkanContext *s, FFVkExecContext *e, FFVulkanShader *sh, int set,
                            int binding, int element, VkImageView view, VkImageLayout layout, VkSampler sampler)
{
    const VkDescriptorImageInfo image = { .sampler = sampler, .imageView = view, .imageLayout = layout };
    return vkd_write(s, e, sh, set, binding, element, &image, NULL);
}

void ff_vk_shader_update_img_array(FFVulkanContext *s, FFVkExecContext *e, FFVulkanShader *sh,
                                   AVFrame *frame, VkImageView *views, int set, int binding,
                                   VkImageLayout layout, VkSampler sampler)
{
    const AVHWFramesContext *frames = (const AVHWFramesContext *)frame->hw_frames_ctx->data;
    ViveDescriptorPlanes p = { s, e, sh, set, binding, views, layout, sampler };
    av_assert0(vive_vkbind_images(VDK_ADDR(&p), (int64_t)av_pix_fmt_count_planes(frames->sw_format)));
}

int ff_vk_shader_update_desc_buffer(FFVulkanContext *s, FFVkExecContext *e, FFVulkanShader *sh,
                                    int set, int binding, int elem, FFVkBuffer *buf,
                                    VkDeviceSize offset, VkDeviceSize len, VkFormat fmt)
{
    VkDescriptorBufferInfo b = { .buffer = buf->buf, .range = len };
    av_assert0(vive_vkbind_offset(buf->virtual_offset, offset, &b.offset));
    return vkd_write(s, e, sh, set, binding, elem, NULL, &b);
}

void ff_vk_shader_update_push_const(FFVulkanContext *s, FFVkExecContext *e, FFVulkanShader *sh,
                                    VkShaderStageFlagBits stage, int at, size_t size, void *data)
{
    av_assert0(vive_vkbind_constants(VDK_ADDR(s), VDK_ADDR(e), VDK_ADDR(sh), stage, at, size, VDK_ADDR(data)));
}

void ff_vk_exec_bind_shader(FFVulkanContext *s, FFVkExecContext *e, const FFVulkanShader *sh)
{
    av_assert0(vive_vkbind_bind(VDK_ADDR(s), VDK_ADDR(e), VDK_ADDR(sh), VDK_ADDR(e->parent), e->idx,
                                sh->use_push, s->extensions & FF_VK_EXT_SHADER_OBJECT));
}

#undef VDK_PTR
#undef VDK_ADDR
#undef VDK_CONTEXT
#undef VDK_SHADER
#undef VDK_EXEC
#undef VDK_POOL
#undef VDK_DATA
#undef VDK_JOB
