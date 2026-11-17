/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vulkan_pipeline.h"
#include <vkpl_messages.h>
#define VKP_PTR(v) ((void *)(uintptr_t)(v))
#define VKP_WORD(v) ((uint64_t)(uintptr_t)(v))
typedef struct VkPJob {
    FFVulkanContext *ctx;
    FFVulkanShader *sh;
    const char *entry;
    const uint8_t *code;
    size_t bytes, input, binary;
    uint8_t *payload;
    VkShaderModule module;
    VkSpecializationInfo *saved, local;
    VkSpecializationMapEntry group[3];
    uint32_t old_count;
    size_t old_bytes;
} VkPJob;
typedef struct VkPSampler { FFVulkanContext *ctx; VkSampler *output; int unnormalized; VkFilter filter; } VkPSampler;

int ff_vk_shader_link(FFVulkanContext *ctx, FFVulkanShader *sh, const char *code, size_t n, const char *entry)
{
    VkPJob j={.ctx=ctx,.sh=sh,.entry=entry,.code=(const uint8_t *)code,.bytes=n,.input=n}; uint64_t result;
    av_assert0(vive_vkpl_link(VKP_WORD(&j),AVERROR(EINVAL),AVERROR_EXTERNAL,&result)); return (int)result;
}
void ff_vk_shader_free(FFVulkanContext *ctx, FFVulkanShader *sh)
{
    VkPJob j={.ctx=ctx,.sh=sh}; av_assert0(vive_vkpl_release(VKP_WORD(&j)));
}
int ff_vk_shader_add_push_const(FFVulkanShader *sh, int offset, int bytes, VkShaderStageFlagBits stages)
{
    av_assert0(vive_vkpl_push(VKP_WORD(sh),(unsigned)offset,(unsigned)bytes,stages)); return 0;
}
int ff_vk_init_sampler(FFVulkanContext *s, VkSampler *out, int unnorm_coords, VkFilter filter)
{
    VkPSampler j={s,out,unnorm_coords,filter}; uint64_t result;
    av_assert0(vive_vkpl_sampler(VKP_WORD(&j),(unsigned)unnorm_coords,VK_SAMPLER_MIPMAP_MODE_NEAREST,
                                 VK_SAMPLER_MIPMAP_MODE_LINEAR,AVERROR_EXTERNAL,&result)); return (int)result;
}

bool ff_vkpl_set_layout(uint64_t ptr, uint64_t i, uint64_t push, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    FFVulkanShader *shd = j->sh;
    FFVulkanDescriptorSet *set = &shd->desc_set[i];
    VkDescriptorSetLayoutCreateInfo desc_layout_create = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = set->nb_bindings,
        .pBindings = set->binding,
        .flags = push ?
                 VK_DESCRIPTOR_SET_LAYOUT_CREATE_PUSH_DESCRIPTOR_BIT_KHR :
                 0x0,
    };
    *result = (int64_t)vk->CreateDescriptorSetLayout(s->hwctx->act_dev, &desc_layout_create, s->hwctx->alloc, &shd->desc_layout[i]);
    return true;
}
bool ff_vkpl_pipeline_layout(uint64_t ptr, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    FFVulkanShader *shd = j->sh;
    VkPipelineLayoutCreateInfo pipeline_layout_info = {
        .sType                  = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .pSetLayouts            = shd->desc_layout,
        .setLayoutCount         = shd->nb_descriptor_sets,
        .pushConstantRangeCount = shd->push_consts_num,
        .pPushConstantRanges    = shd->push_consts,
    };
    *result = (int64_t)vk->CreatePipelineLayout(s->hwctx->act_dev, &pipeline_layout_info, s->hwctx->alloc, &shd->pipeline_layout);
    return true;
}
bool ff_vkpl_shader_module(uint64_t ptr, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    const uint8_t *spirv = j->code; size_t spirv_len = j->bytes; VkShaderModule *mod = &j->module;
    VkShaderModuleCreateInfo shader_module_info = {
        .sType    = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .pNext    = NULL,
        .flags    = 0x0,
        .pCode    = (void *)spirv,
        .codeSize = spirv_len,
    };
    *result = (int64_t)vk->CreateShaderModule(s->hwctx->act_dev, &shader_module_info, s->hwctx->alloc, mod);
    return true;
}
bool ff_vkpl_compute_pipeline(uint64_t ptr, uint64_t subgroup, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    FFVulkanShader *shd = j->sh;
    VkShaderModule mod = j->module; const char *entrypoint = j->entry;
    VkComputePipelineCreateInfo pipeline_create_info = {
        .sType  = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .flags = 0x0,
        .layout = shd->pipeline_layout,
        .stage = (VkPipelineShaderStageCreateInfo) {
            .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
            .pNext = subgroup ?
                     &shd->subgroup_info : NULL,
            .pName = entrypoint,
            .flags = subgroup ?
                     VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT : 0x0,
            .stage = shd->stage,
            .module = mod,
            .pSpecializationInfo = shd->specialization_info,
        },
    };
    *result = (int64_t)vk->CreateComputePipelines(s->hwctx->act_dev, VK_NULL_HANDLE, 1, &pipeline_create_info, s->hwctx->alloc, &shd->pipeline);
    return true;
}
bool ff_vkpl_shader_object(uint64_t ptr, uint64_t subgroup, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    FFVulkanShader *shd = j->sh;
    const uint8_t *spirv = j->code; size_t spirv_len = j->bytes; const char *entrypoint = j->entry;
    VkShaderCreateInfoEXT shader_obj_create = {
        .sType = VK_STRUCTURE_TYPE_SHADER_CREATE_INFO_EXT,
        .flags = subgroup ?
                 VK_SHADER_CREATE_REQUIRE_FULL_SUBGROUPS_BIT_EXT : 0x0,
        .stage = shd->stage,
        .nextStage = 0,
        .codeType = VK_SHADER_CODE_TYPE_SPIRV_EXT,
        .pCode = spirv,
        .codeSize = spirv_len,
        .pName = entrypoint,
        .pSetLayouts = shd->desc_layout,
        .setLayoutCount = shd->nb_descriptor_sets,
        .pushConstantRangeCount = shd->push_consts_num,
        .pPushConstantRanges = shd->push_consts,
        .pSpecializationInfo = shd->specialization_info,
    };
    *result = (int64_t)vk->CreateShadersEXT(s->hwctx->act_dev, 1, &shader_obj_create, s->hwctx->alloc, &shd->object);
    return true;
}
bool ff_vkpl_sampler_create(uint64_t ptr, uint64_t mode, uint64_t *result)
{
    VkPSampler *j = VKP_PTR(ptr);
    FFVulkanContext *s = j->ctx;
    FFVulkanFunctions *vk = &s->vkfn;
    VkFilter filt = j->filter; int unnorm_coords = j->unnormalized; VkSampler *sampler = j->output;
    VkSamplerCreateInfo sampler_info = {
        .sType = VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO,
        .magFilter = filt,
        .minFilter = sampler_info.magFilter,
        .mipmapMode = (VkSamplerMipmapMode)mode,
        .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
        .addressModeV = sampler_info.addressModeU,
        .addressModeW = sampler_info.addressModeU,
        .anisotropyEnable = VK_FALSE,
        .compareOp = VK_COMPARE_OP_NEVER,
        .borderColor = VK_BORDER_COLOR_FLOAT_TRANSPARENT_BLACK,
        .unnormalizedCoordinates = unnorm_coords,
    };
    *result = (int64_t)vk->CreateSampler(s->hwctx->act_dev, &sampler_info, s->hwctx->alloc, sampler);
    return true;
}
bool ff_vkpl_info(uint64_t ptr, uint64_t *pre, uint64_t *compressed, uint64_t *object,
                  uint64_t *compute, uint64_t *subgroup, uint64_t *sets, uint64_t *push, uint64_t *limit)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanShader *sh = j->sh;
    *pre = sh->precompiled; *compressed = CONFIG_SHADER_COMPRESSION;
    *object = j->ctx->extensions & FF_VK_EXT_SHADER_OBJECT;
    *compute = sh->bind_point == VK_PIPELINE_BIND_POINT_COMPUTE;
    *subgroup = sh->subgroup_info.requiredSubgroupSize; *sets = sh->nb_descriptor_sets;
    *push = j->ctx->extensions & FF_VK_EXT_PUSH_DESCRIPTOR; *limit = j->ctx->push_desc_props.maxPushDescriptors;
    return true;
}
bool ff_vkpl_range(uint64_t ptr, uint64_t *n, uint64_t *singular)
{
    FFVulkanDescriptorSet *set = &((VkPJob *)VKP_PTR(ptr))->sh->desc_set[0];
    *n = FFMAX(0,set->nb_bindings); *singular = set->singular; return true;
}
bool ff_vkpl_choose(uint64_t ptr, uint64_t push) { ((VkPJob *)VKP_PTR(ptr))->sh->use_push=push; return true; }
bool ff_vkpl_binary_size(uint64_t ptr, uint64_t *result)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    *result = (int64_t)s->vkfn.GetShaderBinaryDataEXT(s->hwctx->act_dev,j->sh->object,&j->binary,NULL);
    return true;
}
bool ff_vkpl_release_module(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    s->vkfn.DestroyShaderModule(s->hwctx->act_dev,j->module,s->hwctx->alloc); return true;
}
bool ff_vkpl_error(uint64_t ptr, uint64_t kind, uint64_t code)
{
    av_log(((VkPJob *)VKP_PTR(ptr))->ctx, AV_LOG_ERROR, vkpl_errors[kind], ff_vk_ret2str((VkResult)code)); return true;
}
bool ff_vkpl_unsupported(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr);
    av_log(j->ctx,AV_LOG_ERROR,vkpl_errors[6],j->sh->bind_point); return true;
}
bool ff_vkpl_spec_begin(uint64_t ptr, uint64_t *entries, uint64_t *bytes)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanShader *sh = j->sh;
    j->saved = sh->specialization_info;
    if (!j->saved) {
        j->local = (VkSpecializationInfo){ .pMapEntries = j->group, .pData = sh->lg_size };
        sh->specialization_info = &j->local;
    }
    *entries = j->old_count = sh->specialization_info->mapEntryCount;
    *bytes = j->old_bytes = sh->specialization_info->dataSize;
    return true;
}
bool ff_vkpl_spec_entry(uint64_t ptr, uint64_t row, uint64_t id, uint64_t offset)
{
    VkPJob *j = VKP_PTR(ptr); VkSpecializationMapEntry *list = (void *)j->sh->specialization_info->pMapEntries;
    list[row] = (VkSpecializationMapEntry){ .constantID = id, .offset = offset, .size = sizeof(uint32_t) }; return true;
}
bool ff_vkpl_spec_data(uint64_t ptr, uint64_t entries, uint64_t bytes)
{
    VkPJob *j = VKP_PTR(ptr); VkSpecializationInfo *spec = j->sh->specialization_info;
    if (j->saved) memcpy((uint8_t *)spec->pData + j->old_bytes, j->sh->lg_size, 3*sizeof(uint32_t));
    spec->mapEntryCount = entries; spec->dataSize = bytes; return true;
}
bool ff_vkpl_spec_end(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr);
    j->sh->specialization_info->mapEntryCount = j->old_count;
    j->sh->specialization_info->dataSize = j->old_bytes;
    j->sh->specialization_info = j->saved; return true;
}
bool ff_vkpl_inflate(uint64_t ptr, uint64_t *status)
{
#if CONFIG_SHADER_COMPRESSION
    VkPJob *j = VKP_PTR(ptr); size_t bytes;
    int rc = ff_zlib_expand(j->ctx, &j->payload, &bytes, j->code, j->bytes);
    if (rc >= 0) { j->code = j->payload; j->bytes = bytes; }
    *status = (int64_t)rc;
#else
    *status = 0;
#endif
    return true;
}
bool ff_vkpl_release_payload(uint64_t ptr) { av_free(((VkPJob *)VKP_PTR(ptr))->payload); return true; }
bool ff_vkpl_sizes(uint64_t ptr, uint64_t *named, uint64_t *input, uint64_t *expanded, uint64_t *binary)
{
    VkPJob *j = VKP_PTR(ptr); *named = j->sh->name != NULL; *input = j->input; *expanded = j->bytes; *binary = j->binary; return true;
}
bool ff_vkpl_success_name(uint64_t ptr, uint64_t named)
{
    VkPJob *j = VKP_PTR(ptr);
    if (named) av_log(j->ctx,AV_LOG_VERBOSE,vkpl_sizes[1],j->sh->name);
    else av_log(j->ctx,AV_LOG_VERBOSE,"Shader linked, size:");
    return true;
}
bool ff_vkpl_success_size(uint64_t ptr, uint64_t kind, uint64_t size)
{
    av_log(((VkPJob *)VKP_PTR(ptr))->ctx,AV_LOG_VERBOSE,vkpl_sizes[kind+2],(size_t)size); return true;
}
bool ff_vkpl_success_end(uint64_t ptr) { av_log(((VkPJob *)VKP_PTR(ptr))->ctx,AV_LOG_VERBOSE,"\n"); return true; }
bool ff_vkpl_finish_source(uint64_t ptr, uint64_t *mask, uint64_t *sets)
{
    FFVulkanShader *sh = ((VkPJob *)VKP_PTR(ptr))->sh;
    av_bprint_finalize(&sh->src,NULL);
    *mask = !!sh->object | (!!sh->pipeline << 1) | (!!sh->pipeline_layout << 2);
    *sets = sh->nb_descriptor_sets; return true;
}
bool ff_vkpl_destroy_object(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    s->vkfn.DestroyShaderEXT(s->hwctx->act_dev,j->sh->object,s->hwctx->alloc); return true;
}
bool ff_vkpl_destroy_pipeline(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    s->vkfn.DestroyPipeline(s->hwctx->act_dev,j->sh->pipeline,s->hwctx->alloc); return true;
}
bool ff_vkpl_destroy_layout(uint64_t ptr)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    s->vkfn.DestroyPipelineLayout(s->hwctx->act_dev,j->sh->pipeline_layout,s->hwctx->alloc); return true;
}
bool ff_vkpl_descriptor_at(uint64_t ptr, uint64_t i, uint64_t *present)
{
    *present = ((VkPJob *)VKP_PTR(ptr))->sh->desc_layout[i] != VK_NULL_HANDLE; return true;
}
bool ff_vkpl_destroy_descriptor(uint64_t ptr, uint64_t i)
{
    VkPJob *j = VKP_PTR(ptr); FFVulkanContext *s = j->ctx;
    s->vkfn.DestroyDescriptorSetLayout(s->hwctx->act_dev,j->sh->desc_layout[i],s->hwctx->alloc); return true;
}
bool ff_vkpl_sampler_error(uint64_t ptr, uint64_t code)
{
    av_log(((VkPSampler *)VKP_PTR(ptr))->ctx,AV_LOG_ERROR,vkpl_errors[5],ff_vk_ret2str((VkResult)code)); return true;
}
bool ff_vkpl_push_count(uint64_t sh, uint64_t *index)
{
    *index = ((FFVulkanShader *)VKP_PTR(sh))->push_consts_num; return true;
}
bool ff_vkpl_push_record(uint64_t ptr, uint64_t i, uint64_t count, uint64_t offset, uint64_t bytes, uint64_t stages)
{
    FFVulkanShader *sh = VKP_PTR(ptr);
    sh->push_consts_num = count; av_assert1(sh->push_consts_num < FF_VK_MAX_PUSH_CONSTS);
    sh->push_consts[i] = (VkPushConstantRange){ .stageFlags = stages, .offset = offset, .size = bytes }; return true;
}
