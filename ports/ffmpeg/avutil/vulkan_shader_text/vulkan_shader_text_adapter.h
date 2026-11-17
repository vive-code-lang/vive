/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vulkan_shader_text.h"
#define VST_PTR(word) ((void *)(uintptr_t)(word))
#define VST_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))
#define VST_OUT(word) ((AVBPrint *)(uintptr_t)(word))
#define VKST_LITERAL(name, text) \
    bool ff_vkst_##name(uint64_t out) { av_bprint_append_data(VST_OUT(out), text, sizeof(text) - 1); return true; }
typedef struct VkSTDescriptor { const char *label; unsigned properties; } VkSTDescriptor;
#include <vkst_catalog.h>
#undef VKST_LITERAL

typedef struct VkSTJob {
    FFVulkanShader *shader;
    FFVulkanDescriptorSet *set;
    const FFVulkanDescriptorSetBinding *descs;
    const char *const *extensions;
    int count;
} VkSTJob;
typedef struct VkSTPrint { AVBPrint buf; const char *text; } VkSTPrint;

static unsigned vkst_load(FFVulkanShader *shader, VkPipelineStageFlags stage,
                          VkSpecializationInfo *spec, const uint32_t group[3])
{
    static const VkPipelineBindPoint bind[] = { VK_PIPELINE_BIND_POINT_GRAPHICS,
        VK_PIPELINE_BIND_POINT_COMPUTE, VK_PIPELINE_BIND_POINT_RAY_TRACING_KHR };
    const unsigned ray = VK_SHADER_STAGE_ANY_HIT_BIT_KHR | VK_SHADER_STAGE_CALLABLE_BIT_KHR |
        VK_SHADER_STAGE_CLOSEST_HIT_BIT_KHR | VK_SHADER_STAGE_INTERSECTION_BIT_KHR |
        VK_SHADER_STAGE_MISS_BIT_KHR | VK_SHADER_STAGE_RAYGEN_BIT_KHR;
    uint64_t index;
    av_assert0(vive_vkst_stage(stage, VK_SHADER_STAGE_COMPUTE_BIT, ray, &index));
    shader->stage = stage; shader->precompiled = 1; shader->specialization_info = spec;
    memcpy(shader->lg_size, group, 3*sizeof(*group)); shader->bind_point = bind[index];
    return index;
}
int ff_vk_shader_load(FFVulkanShader *shd, VkPipelineStageFlags stage, VkSpecializationInfo *spec,
                      uint32_t wg_size[3], uint32_t required_subgroup_size)
{
    vkst_load(shd, stage, spec, wg_size); return 0;
}
int ff_vk_shader_init(FFVulkanContext *s, FFVulkanShader *shd, const char *name, VkPipelineStageFlags stage,
                      const char *extensions[], int n, int x, int y, int z, uint32_t subgroup)
{
    VkSTJob job = { .shader = shd, .extensions = extensions };
    unsigned group = vkst_load(shd, stage, NULL, (uint32_t[]){ x, y, z });
    shd->name = name; shd->precompiled = 0; av_bprint_init(&shd->src, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_vkst_header(VST_WORD(&job), VST_WORD(&shd->src), stage,
        VK_SHADER_STAGE_MESH_BIT_EXT, VK_SHADER_STAGE_TASK_BIT_EXT, group, subgroup,
        s->extensions & FF_VK_EXT_EXPECT_ASSUME, s->extensions & FF_VK_EXT_DEBUG_UTILS,
        s->extensions & FF_VK_EXT_RELAXED_EXTENDED_INSTR, (int64_t)n));
    return 0;
}
void ff_vk_shader_print(void *ctx, FFVulkanShader *shd, int prio)
{
    VkSTPrint out = { .text = shd->src.str };
    av_bprint_init(&out.buf, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_vkst_print_lines(VST_WORD(&out), (const uint8_t *)out.text, strlen(out.text)));
    av_log(ctx, prio, "Shader %s: \n%s", shd->name, out.buf.str);
    av_bprint_finalize(&out.buf, NULL);
}
int ff_vk_shader_add_descriptor_set(FFVulkanContext *s, FFVulkanShader *shader,
                                    const FFVulkanDescriptorSetBinding *bindings, int n,
                                    int singular, int print_to_shader_only)
{
    VkSTJob job = { .shader = shader, .descs = bindings, .count = n };
    av_assert0(vive_vkst_descriptors(VST_WORD(&job), (int64_t)n, (unsigned)singular, print_to_shader_only != 0));
    return 0;
}

bool ff_vkst_comment(uint64_t job, uint64_t shader)
{
    VkSTJob *input = VST_PTR(job);
    av_bprintf(&input->shader->src, "/* %s shader: %s */\n", vkst_classes[shader], input->shader->name);
    return true;
}
bool ff_vkst_subgroup(uint64_t job, uint64_t size)
{
    VkSTJob *input = VST_PTR(job);
    input->shader->subgroup_info.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO;
    input->shader->subgroup_info.requiredSubgroupSize = size;
    return true;
}
bool ff_vkst_extension(uint64_t job, uint64_t index)
{
    VkSTJob *input = VST_PTR(job);
    av_bprintf(&input->shader->src, "#extension %s : require\n", input->extensions[index]);
    return true;
}
bool ff_vkst_workgroup(uint64_t job)
{
    VkSTJob *input = VST_PTR(job);
    av_bprintf(&input->shader->src, "layout (local_size_x = %i, local_size_y = %i, local_size_z = %i) in;\n",
               input->shader->lg_size[0], input->shader->lg_size[1], input->shader->lg_size[2]);
    return true;
}
bool ff_vkst_line(uint64_t job, uint64_t n, uint64_t start, uint64_t count)
{
    VkSTPrint *p = VST_PTR(job);
    av_bprintf(&p->buf, "%i\t", (int)n);
    av_bprint_append_data(&p->buf, p->text + start, count);
    return true;
}
bool ff_vkst_set_info(uint64_t job, uint64_t *out, uint64_t *compiled, uint64_t *sets)
{
    VkSTJob *input = VST_PTR(job);
    *out = VST_WORD(&input->shader->src); *compiled = input->shader->precompiled; *sets = input->shader->nb_descriptor_sets;
    return true;
}
bool ff_vkst_begin(uint64_t job, uint64_t count)
{
    VkSTJob *input = VST_PTR(job);
    input->set = &input->shader->desc_set[input->shader->nb_descriptor_sets++];
    av_assert1(input->shader->nb_descriptor_sets < FF_VK_MAX_DESCRIPTOR_SETS);
    av_assert1(input->count < FF_VK_MAX_DESCRIPTOR_BINDINGS);
    return true;
}
bool ff_vkst_binding(uint64_t job, uint64_t i, uint64_t *kind, uint64_t *elems)
{
    VkSTJob *input = VST_PTR(job);
    *kind = input->descs[i].type; *elems = input->descs[i].elems;
    return true;
}
bool ff_vkst_write_binding(uint64_t job, uint64_t i, uint64_t count)
{
    VkSTJob *input = VST_PTR(job);
    const FFVulkanDescriptorSetBinding *src = &input->descs[i];
    input->set->binding[i] = (VkDescriptorSetLayoutBinding){
        .binding=i, .descriptorType=src->type, .descriptorCount=count,
        .stageFlags=src->stages, .pImmutableSamplers=src->samplers,
    };
    return true;
}
bool ff_vkst_pool_count(uint64_t job, uint64_t *n)
{
    VkSTJob *input = VST_PTR(job);
    *n = input->shader->nb_desc_pool_size;
    return true;
}
bool ff_vkst_pool_type(uint64_t job, uint64_t j, uint64_t *kind)
{
    VkSTJob *input = VST_PTR(job);
    *kind = input->shader->desc_pool_size[j].type;
    return true;
}
bool ff_vkst_new_type(uint64_t job, uint64_t kind, uint64_t at)
{
    VkSTJob *input = VST_PTR(job);
    input->shader->nb_desc_pool_size++;
    av_assert1(input->shader->nb_desc_pool_size < FF_VK_MAX_DESCRIPTOR_TYPES);
    input->shader->desc_pool_size[at].type = kind;
    return true;
}
bool ff_vkst_add_count(uint64_t job, uint64_t j, uint64_t count)
{
    VkSTJob *input = VST_PTR(job);
    input->shader->desc_pool_size[j].descriptorCount += count;
    return true;
}
bool ff_vkst_finish(uint64_t job, uint64_t count, uint64_t singular)
{
    VkSTJob *input = VST_PTR(job);
    input->set->singular = (int)singular; input->set->nb_bindings = input->count;
    return true;
}
bool ff_vkst_label(uint64_t job, uint64_t i, uint64_t *properties, uint64_t *typename, uint64_t *name, uint64_t *layout, uint64_t *qualifier, uint64_t *content, uint64_t *dims, uint64_t *belem, uint64_t *elem)
{
    VkSTJob *input = VST_PTR(job);
    const FFVulkanDescriptorSetBinding *v = &input->descs[i];
    const VkSTDescriptor *desc = &vkst_kinds[v->type];
    *properties = desc->properties; *typename = VST_WORD(desc->label); *name = VST_WORD(v->name);
    *layout = VST_WORD(v->mem_layout); *qualifier = VST_WORD(v->mem_quali); *content = VST_WORD(v->buf_content);
    *dims = v->dimensions; *belem = v->buf_elems; *elem = v->elems;
    return true;
}
bool ff_vkst_length(uint64_t text, uint64_t *n)
{
    *n = strlen(VST_PTR(text));
    return true;
}
bool ff_vkst_byte(uint64_t text, uint64_t at, uint64_t *value)
{
    *value = ((const uint8_t *)VST_PTR(text))[at];
    return true;
}
bool ff_vkst_layout_begin(uint64_t out, uint64_t set, uint64_t i)
{
    av_bprintf(VST_OUT(out), "layout (set = %i, binding = %i", (int)set, (int)i);
    return true;
}
bool ff_vkst_dimension(uint64_t out, uint64_t dims)
{
    av_bprintf(VST_OUT(out), "%iD", (int)dims);
    return true;
}
bool ff_vkst_index(uint64_t out, uint64_t n)
{
    av_bprintf(VST_OUT(out), "[%i]", (int)n);
    return true;
}
bool ff_vkst_string(uint64_t out, uint64_t string)
{
    av_bprintf(VST_OUT(out), "%s", (const char *)VST_PTR(string));
    return true;
}
