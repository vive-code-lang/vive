/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"
#include "libavutil/mem.h"
#if CONFIG_SHADER_COMPRESSION
#include <zlib.h>
#endif
static int failure, serial, modules, destroyed;
static void num(uint64_t n) { fwrite(&n,sizeof(n),1,stdout); }
static void check(int ok) { if (!ok) abort(); }
static VkResult event(int id) { num(id); return failure == id ? VK_ERROR_DEVICE_LOST : VK_SUCCESS; }
static void logger(void *ctx,int level,const char *fmt,va_list args) { (void)ctx; num(level); vprintf(fmt,args); }
static void spec(const VkSpecializationInfo *s)
{
    num(s != NULL); if (!s) return;
    num(s->mapEntryCount); num(s->dataSize);
    for (unsigned i=0;i<s->mapEntryCount;i++) {
        num(s->pMapEntries[i].constantID); num(s->pMapEntries[i].offset); num(s->pMapEntries[i].size);
    }
    fwrite(s->pData,1,s->dataSize,stdout);
}
static VkResult VKAPI_CALL desc_layout(VkDevice d,const VkDescriptorSetLayoutCreateInfo *v,
                                       const VkAllocationCallbacks *a,VkDescriptorSetLayout *out)
{
    (void)d;(void)a; num(v->sType);num(v->flags);num(v->bindingCount);
    for(unsigned i=0;i<v->bindingCount;i++){num(v->pBindings[i].descriptorCount);num(v->pBindings[i].descriptorType);}
    VkResult r=event(1);if(!r)*out=(VkDescriptorSetLayout)(uintptr_t)++serial;return r;
}
static VkResult VKAPI_CALL pipe_layout(VkDevice d,const VkPipelineLayoutCreateInfo *v,
                                       const VkAllocationCallbacks *a,VkPipelineLayout *out)
{
    (void)d;(void)a;num(v->sType);num(v->setLayoutCount);num(v->pushConstantRangeCount);
    for(unsigned i=0;i<v->setLayoutCount;i++)num((uintptr_t)v->pSetLayouts[i]);
    for(unsigned i=0;i<v->pushConstantRangeCount;i++){num(v->pPushConstantRanges[i].stageFlags);num(v->pPushConstantRanges[i].offset);num(v->pPushConstantRanges[i].size);}
    VkResult r=event(2);if(!r)*out=(VkPipelineLayout)(uintptr_t)++serial;return r;
}
static VkResult VKAPI_CALL module(VkDevice d,const VkShaderModuleCreateInfo *v,
                                  const VkAllocationCallbacks *a,VkShaderModule *out)
{
    (void)d;(void)a;num(v->sType);num(v->codeSize);fwrite(v->pCode,1,v->codeSize,stdout);
    VkResult r=event(3);if(!r){modules++;*out=(VkShaderModule)(uintptr_t)++serial;}return r;
}
static VkResult VKAPI_CALL pipeline(VkDevice d,VkPipelineCache cache,uint32_t n,const VkComputePipelineCreateInfo *v,
                                    const VkAllocationCallbacks *a,VkPipeline *out)
{
    (void)d;(void)a;num(!cache);num(n);num(v->sType);num((uintptr_t)v->layout);
    num(v->stage.sType);num(v->stage.flags);num(v->stage.stage);num((uintptr_t)v->stage.module);puts(v->stage.pName);
    const VkPipelineShaderStageRequiredSubgroupSizeCreateInfo *g=v->stage.pNext;
    num(g ? g->requiredSubgroupSize : 0);spec(v->stage.pSpecializationInfo);
    VkResult r=event(4);if(!r)*out=(VkPipeline)(uintptr_t)++serial;return r;
}
static VkResult VKAPI_CALL object(VkDevice d,uint32_t n,const VkShaderCreateInfoEXT *v,
                                  const VkAllocationCallbacks *a,VkShaderEXT *out)
{
    (void)d;(void)a;num(n);num(v->sType);num(v->flags);num(v->stage);num(v->nextStage);num(v->codeType);num(v->codeSize);
    fwrite(v->pCode,1,v->codeSize,stdout);puts(v->pName);num(v->setLayoutCount);num(v->pushConstantRangeCount);spec(v->pSpecializationInfo);
    VkResult r=event(5);if(!r)*out=(VkShaderEXT)(uintptr_t)++serial;return r;
}
static VkResult VKAPI_CALL binary(VkDevice d,VkShaderEXT o,size_t *n,void *data)
{
    (void)d;num((uintptr_t)o);check(!data);*n=3079;return event(6);
}
static VkResult VKAPI_CALL sampler(VkDevice d,const VkSamplerCreateInfo *v,const VkAllocationCallbacks *a,VkSampler *out)
{
    (void)d;(void)a;num(v->sType);num(v->magFilter);num(v->minFilter);num(v->mipmapMode);
    num(v->addressModeU);num(v->addressModeV);num(v->addressModeW);num(v->anisotropyEnable);num(v->compareOp);
    num(v->borderColor);num(v->unnormalizedCoordinates);VkResult r=event(7);if(!r)*out=(VkSampler)(uintptr_t)++serial;return r;
}
#define DROP(name,type,id,after) static void VKAPI_CALL name(VkDevice d,type h,const VkAllocationCallbacks *a) \
    { (void)d;(void)a;num(id);num((uintptr_t)h);after; }
DROP(drop_module,VkShaderModule,23,destroyed++)
DROP(drop_object,VkShaderEXT,25,(void)0)
DROP(drop_pipe,VkPipeline,24,(void)0)
DROP(drop_layout,VkPipelineLayout,22,(void)0)
DROP(drop_desc,VkDescriptorSetLayout,21,(void)0)
static FFVulkanContext context(AVVulkanDeviceContext *hw)
{
    FFVulkanContext s={.hwctx=hw};
    s.vkfn.CreateDescriptorSetLayout=desc_layout;s.vkfn.CreatePipelineLayout=pipe_layout;s.vkfn.CreateShaderModule=module;
    s.vkfn.CreateComputePipelines=pipeline;s.vkfn.CreateShadersEXT=object;s.vkfn.GetShaderBinaryDataEXT=binary;
    s.vkfn.DestroyShaderModule=drop_module;s.vkfn.DestroyShaderEXT=drop_object;s.vkfn.DestroyPipeline=drop_pipe;
    s.vkfn.DestroyPipelineLayout=drop_layout;s.vkfn.DestroyDescriptorSetLayout=drop_desc;s.vkfn.CreateSampler=sampler;
    return s;
}
static int row(int flags,int fault,const char *special)
{
    const uint32_t words[]={0x07230203,0x10600,0x1122aabb,33,0,55};
    AVVulkanDeviceContext hw={0};FFVulkanContext s=context(&hw);FFVulkanShader sh={0};failure=fault;
    SPEC_LIST_CREATE(ext,2,8);uint32_t value=0x10203040;SPEC_LIST_ADD(ext,91,32,value);
    sh.stage=VK_SHADER_STAGE_COMPUTE_BIT;sh.bind_point=VK_PIPELINE_BIND_POINT_COMPUTE;sh.lg_size[0]=4;sh.lg_size[1]=8;sh.lg_size[2]=2;
    sh.name=flags&1 ? "gpu%shader" : NULL;sh.precompiled=(flags>>1)&1;
    sh.specialization_info=flags&4 ? ext : NULL;
    if(flags&8) {s.extensions |= FF_VK_EXT_SHADER_OBJECT;sh.subgroup_info.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_REQUIRED_SUBGROUP_SIZE_CREATE_INFO;sh.subgroup_info.requiredSubgroupSize=16;}
    if(flags&16)s.extensions|=FF_VK_EXT_PUSH_DESCRIPTOR;
    s.push_desc_props.maxPushDescriptors=flags%5;sh.nb_descriptor_sets=flags%3;
    av_bprint_init(&sh.src,0,AV_BPRINT_SIZE_UNLIMITED);
    for(int i=0;i<sh.nb_descriptor_sets;i++){
        sh.desc_set[i].nb_bindings=1+(flags%3);sh.desc_set[i].singular=(flags>>5)&1;
        for(int j=0;j<sh.desc_set[i].nb_bindings;j++){sh.desc_set[i].binding[j].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;sh.desc_set[i].binding[j].descriptorCount=j+1;}
    }
    ff_vk_shader_add_push_const(&sh,0,8,VK_SHADER_STAGE_COMPUTE_BIT);
    ff_vk_shader_add_push_const(&sh,8,12,VK_SHADER_STAGE_FRAGMENT_BIT);
    if(special && !strcmp(special,"--unsupported")){sh.stage=VK_SHADER_STAGE_FRAGMENT_BIT;sh.bind_point=VK_PIPELINE_BIND_POINT_GRAPHICS;s.extensions&=~FF_VK_EXT_SHADER_OBJECT;}
    const uint8_t *data=(const uint8_t *)words;size_t bytes=sizeof(words);
#if CONFIG_SHADER_COMPRESSION
    uint8_t packed[128];uLongf len=sizeof(packed);
    if(sh.precompiled && !(special && !strcmp(special,"--bad-compression"))){check(compress(packed,&len,data,bytes)==Z_OK);data=packed;bytes=len;}
#endif
    int rc=ff_vk_shader_link(&s,&sh,(const char *)data,bytes,"main");
    num(rc);num(sh.use_push);num(ext->mapEntryCount);num(ext->dataSize);
    ff_vk_shader_free(&s,&sh);
    if(special) {
        if(!strcmp(special,"--unsupported"))return rc!=AVERROR(EINVAL) || modules!=destroyed;
        if(!strcmp(special,"--local-spec"))return rc!=0 || sh.specialization_info!=NULL;
#if CONFIG_SHADER_COMPRESSION
        if(!strcmp(special,"--bad-compression"))return rc>=0 || ext->mapEntryCount!=1 || ext->dataSize!=4 || sh.specialization_info!=ext;
#endif
    }
    return 0;
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_TRACE);av_log_set_callback(logger);
    if(argc==2)return row(!strcmp(argv[1],"--bad-compression")?6:2,0,argv[1]);
    for(int flags=0;flags<64;flags++)for(int f=0;f<=6;f++)row(flags,f,NULL);
    AVVulkanDeviceContext hw={0};FFVulkanContext s=context(&hw);
    for(int i=0;i<6;i++){VkSampler out=VK_NULL_HANDLE;failure=i&1?7:0;num(ff_vk_init_sampler(&s,&out,i/2,(i&1)?VK_FILTER_LINEAR:VK_FILTER_NEAREST));num((uintptr_t)out);}
    return ferror(stdout);
}
