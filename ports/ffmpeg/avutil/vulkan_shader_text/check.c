/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/vulkan.h"

static void num(uint64_t word) { fwrite(&word, sizeof(word), 1, stdout); }
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    (void)ctx; num(level); vprintf(fmt, args);
}
static void snapshot(FFVulkanShader *sh)
{
    num(sh->stage); num(sh->bind_point); num(sh->precompiled);
    num(sh->subgroup_info.sType); num(sh->subgroup_info.requiredSubgroupSize);
    for (int i = 0; i < 3; i++) num(sh->lg_size[i]);
    num(sh->nb_descriptor_sets); num(sh->nb_desc_pool_size);
    for (int i = 0; i < sh->nb_descriptor_sets; i++) {
        FFVulkanDescriptorSet *set = &sh->desc_set[i];
        num(set->nb_bindings); num(set->singular);
        for (int j = 0; j < set->nb_bindings; j++) {
            VkDescriptorSetLayoutBinding *b = &set->binding[j];
            num(b->binding); num(b->descriptorType); num(b->descriptorCount); num(b->stageFlags);
            num(b->pImmutableSamplers != NULL);
            if (b->pImmutableSamplers) num((uintptr_t)b->pImmutableSamplers[0]);
        }
    }
    for (int i = 0; i < sh->nb_desc_pool_size; i++) {
        num(sh->desc_pool_size[i].type); num(sh->desc_pool_size[i].descriptorCount);
    }
    num(sh->src.len); fwrite(sh->src.str, 1, sh->src.len, stdout);
}
static void check(unsigned n)
{
    FFVulkanContext s = {0}; FFVulkanShader shader = {0};
    VkShaderStageFlags stages[] = { VK_SHADER_STAGE_COMPUTE_BIT, VK_SHADER_STAGE_FRAGMENT_BIT,
        VK_SHADER_STAGE_RAYGEN_BIT_KHR, VK_SHADER_STAGE_TASK_BIT_EXT, VK_SHADER_STAGE_MESH_BIT_EXT,
        VK_SHADER_STAGE_ANY_HIT_BIT_KHR, VK_SHADER_STAGE_CALLABLE_BIT_KHR,
        VK_SHADER_STAGE_CLOSEST_HIT_BIT_KHR, VK_SHADER_STAGE_INTERSECTION_BIT_KHR,
        VK_SHADER_STAGE_MISS_BIT_KHR, VK_SHADER_STAGE_RAYGEN_BIT_KHR | VK_SHADER_STAGE_MISS_BIT_KHR };
    const char *extensions[] = {"GL_EXT_test_1", "GL_EXT_test_2"};
    if (n & 1) s.extensions |= FF_VK_EXT_EXPECT_ASSUME;
    if (n & 2) s.extensions |= FF_VK_EXT_DEBUG_UTILS;
    if (n & 4) s.extensions |= FF_VK_EXT_RELAXED_EXTENDED_INSTR;
    int prebuilt = n & 8; VkSpecializationInfo spec = {0};
    uint32_t group[] = { n + 3, 2, n % 3 + 1 }; unsigned subgroup = n % 3 ? 0 : 16;
    VkShaderStageFlags stage = stages[n % (sizeof(stages) / sizeof(*stages))];
    if (prebuilt) {
        shader.name = "prebuilt";
        av_bprint_init(&shader.src,0,AV_BPRINT_SIZE_UNLIMITED);
        ff_vk_shader_load(&shader,stage,&spec,group,subgroup);
        if (shader.specialization_info != &spec) abort();
    } else {
        ff_vk_shader_init(&s,&shader,"test%shader",stage,extensions,(n % 3),group[0],group[1],group[2],subgroup);
        if (shader.specialization_info) abort();
    }
    FFVulkanDescriptorSetBinding bindings[11] = {0}; VkSampler sampler = (VkSampler)(uintptr_t)19;
    const char *storage[] = {"rgba8ui", "r8i", "rgba16f", NULL};
    for (int i = 0; i < 11; i++) {
        bindings[i].type = i; bindings[i].name = "channel";
        bindings[i].mem_layout = i == VK_DESCRIPTOR_TYPE_STORAGE_IMAGE ? storage[n%4] : (i&1 ? NULL : "std430");
        bindings[i].mem_quali = (n+i)&1 ? "coherent readonly" : NULL;
        bindings[i].buf_content = "uint field"; bindings[i].dimensions = i%3 + 1;
        bindings[i].elems = (n+i)%4; bindings[i].buf_elems = (n+i)%2 ? 0 : 6;
        bindings[i].stages = stage;
        bindings[i].samplers[0] = i == VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER ? sampler : VK_NULL_HANDLE;
    }
    ff_vk_shader_add_descriptor_set(&s,&shader,bindings,3,n&1,1);
    ff_vk_shader_add_descriptor_set(&s,&shader,bindings,11,n&1,0);
    ff_vk_shader_add_descriptor_set(&s,&shader,bindings+2,6,!(n&1),0);
    ff_vk_shader_add_descriptor_set(&s,&shader,bindings,0,0,1);
    av_bprintf(&shader.src, "\nunterminated");
    snapshot(&shader); ff_vk_shader_print(NULL,&shader,AV_LOG_DEBUG);
    av_bprint_finalize(&shader.src,NULL);
}
int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_TRACE); av_log_set_callback(capture);
    if (argc == 2 && !strcmp(argv[1],"--short")) {
        FFVulkanContext s = {0}; FFVulkanShader sh = {0}; FFVulkanDescriptorSetBinding desc = {0};
        char *empty = av_strdup(""); char *single = av_strdup("i"); desc.name = "field";
        desc.type = VK_DESCRIPTOR_TYPE_STORAGE_IMAGE; desc.dimensions = 2;
        av_bprint_init(&sh.src,0,AV_BPRINT_SIZE_UNLIMITED);
        desc.mem_layout = empty; ff_vk_shader_add_descriptor_set(&s,&sh,&desc,1,0,1);
        desc.mem_layout = single; ff_vk_shader_add_descriptor_set(&s,&sh,&desc,1,0,1);
        if (!strstr(sh.src.str,"uniform image2D") || !strstr(sh.src.str,"uniform iimage2D")) return 1;
        av_free(empty); av_free(single); av_bprint_finalize(&sh.src,NULL); return 0;
    }
    for (unsigned i = 0; i < 176; i++) check(i);
    return ferror(stdout);
}
