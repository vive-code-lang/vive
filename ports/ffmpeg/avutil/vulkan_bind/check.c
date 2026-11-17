/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"
#define H(t,n) ((t)(uintptr_t)(n))
#define ID(h) ((unsigned)(uintptr_t)(h))
static int fail, live, last_count;
static FFVulkanContext vk;
static AVVulkanDeviceContext hw;
static FFVkExecPool pools[2];
static FFVulkanShader sh, single, absent;
static void need(int ok) { if (!ok) abort(); }

static VKAPI_ATTR VkResult VKAPI_CALL make_pool(VkDevice dev, const VkDescriptorPoolCreateInfo *p,
                                               const VkAllocationCallbacks *a, VkDescriptorPool *out)
{
    printf("pool %u", p->maxSets);
    for (unsigned i=0; i<p->poolSizeCount; i++) printf(" %u:%u",p->pPoolSizes[i].type,p->pPoolSizes[i].descriptorCount);
    puts("");
    last_count=p->pPoolSizes[0].descriptorCount;
    if (fail==1) return VK_ERROR_OUT_OF_DEVICE_MEMORY;
    *out=H(VkDescriptorPool,90 + ++live);
    return VK_SUCCESS;
}

static VKAPI_ATTR VkResult VKAPI_CALL alloc_sets(VkDevice dev,const VkDescriptorSetAllocateInfo *p,VkDescriptorSet *out)
{
    printf("sets %u",ID(p->descriptorPool));
    for (unsigned i=0; i<p->descriptorSetCount; i++) {
        printf(" %u",ID(p->pSetLayouts[i]));
        out[i]=H(VkDescriptorSet,100+i);
    }
    puts("");
    return fail==3 ? VK_ERROR_OUT_OF_POOL_MEMORY : VK_SUCCESS;
}

static VKAPI_ATTR void VKAPI_CALL free_pool(VkDevice dev,VkDescriptorPool p,const VkAllocationCallbacks *a)
{
    printf("destroy %u\n", ID(p));
    live--;
}

static void show_write(const VkWriteDescriptorSet *w)
{
    printf(" %u:%u:%u:%u",ID(w->dstSet),w->dstBinding,w->dstArrayElement,w->descriptorType);
    if (w->pImageInfo) {
        const VkDescriptorImageInfo *i=w->pImageInfo;
        printf(" image %u %u %u",ID(i->imageView),i->imageLayout,ID(i->sampler));
    } else {
        const VkDescriptorBufferInfo *b=w->pBufferInfo;
        printf(" buffer %u %"PRIu64" %"PRIu64,ID(b->buffer),(uint64_t)b->offset,(uint64_t)b->range);
    }
    puts("");
}

static VKAPI_ATTR void VKAPI_CALL update(VkDevice d,uint32_t n,const VkWriteDescriptorSet *w,
                                        uint32_t copies,const VkCopyDescriptorSet *c)
{
    need(n==1 && w->descriptorCount==1 && !copies);
    printf("update"); show_write(w);
}

static VKAPI_ATTR void VKAPI_CALL push(VkCommandBuffer b,VkPipelineBindPoint point,VkPipelineLayout l,
                                      uint32_t set,uint32_t n,const VkWriteDescriptorSet *w)
{
    need(n==1 && w->descriptorCount==1);
    printf("push %u %u %u %u",ID(b),point,ID(l),set); show_write(w);
}

static VKAPI_ATTR void VKAPI_CALL bind_pipeline(VkCommandBuffer b,VkPipelineBindPoint point,VkPipeline p)
{ printf("bind %u %u %u\n",ID(b),point,ID(p)); }

static VKAPI_ATTR void VKAPI_CALL bind_object(VkCommandBuffer b,uint32_t n,const VkShaderStageFlagBits *stage,const VkShaderEXT *object)
{ need(n==1); printf("object %u %u %u\n",ID(b),*stage,ID(*object)); }

static VKAPI_ATTR void VKAPI_CALL bind_sets(VkCommandBuffer b,VkPipelineBindPoint point,VkPipelineLayout l,
                                           uint32_t first,uint32_t n,const VkDescriptorSet *sets,uint32_t offsets,const uint32_t *offset)
{
    need(!offsets); printf("bind sets %u %u %u %u",ID(b),point,ID(l),first);
    for (unsigned i=0; i<n; i++) printf(" %u",ID(sets[i]));
    puts("");
}

static VKAPI_ATTR void VKAPI_CALL constants(VkCommandBuffer b,VkPipelineLayout l,VkShaderStageFlags stage,
                                           uint32_t off,uint32_t size,const void *data)
{
    printf("constants %u %u %u %u",ID(b),ID(l),stage,off);
    for (unsigned i=0; i<size; i++) printf(" %02x",((const uint8_t*)data)[i]);
    puts("");
}

static void close_pool(FFVkExecPool *p)
{
    for (int i=0; i<p->nb_reg_shd; i++) {
        FFVulkanShaderData *d=&p->reg_shd[i];
        if (d->desc_pool) free_pool(NULL,d->desc_pool,NULL);
        av_free(d->desc_sets);
    }
}

int main(int argc,char **argv)
{
    FFVkExecPool *p=pools;
    FFVkExecContext e={.parent=p,.idx=1,.buf=H(VkCommandBuffer,55)};
    FFVkBuffer buf={.buf=H(VkBuffer,31),.virtual_offset=UINT64_MAX-12};
    uint8_t data[]={0xfe,0x12,0x61,0xb0};
    VkImageView views[]={H(VkImageView,51),H(VkImageView,52),H(VkImageView,53),H(VkImageView,54)};
    AVHWFramesContext frames={.sw_format=AV_PIX_FMT_YUVA420P};
    AVBufferRef frames_ref={.data=(uint8_t*)&frames};
    AVFrame picture={.hw_frames_ctx=&frames_ref};
    int result=0;
    av_log_set_level(AV_LOG_QUIET);
    vk.hwctx=&hw;
    vk.vkfn=(FFVulkanFunctions){.CreateDescriptorPool=make_pool,.AllocateDescriptorSets=alloc_sets,.DestroyDescriptorPool=free_pool,
        .UpdateDescriptorSets=update,.CmdPushDescriptorSetKHR=push,.CmdPushConstants=constants,
        .CmdBindPipeline=bind_pipeline,.CmdBindShadersEXT=bind_object,.CmdBindDescriptorSets=bind_sets};
    p->pool_size=3;
    sh.stage=VK_SHADER_STAGE_COMPUTE_BIT;sh.bind_point=VK_PIPELINE_BIND_POINT_COMPUTE;
    sh.pipeline=H(VkPipeline,8);sh.pipeline_layout=H(VkPipelineLayout,9);sh.object=H(VkShaderEXT,10);
    need(ff_vk_shader_register_exec(&vk,NULL,&sh)==0);
    ff_vk_exec_bind_shader(&vk,&e,&sh);
    sh.nb_descriptor_sets=sh.nb_desc_pool_size=2;
    sh.desc_pool_size[0]=(VkDescriptorPoolSize){VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,4};
    sh.desc_pool_size[1]=(VkDescriptorPoolSize){VK_DESCRIPTOR_TYPE_STORAGE_IMAGE,2};
    sh.desc_layout[0]=H(VkDescriptorSetLayout,11);sh.desc_layout[1]=H(VkDescriptorSetLayout,12);
    sh.desc_set[0].binding[0].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    sh.desc_set[1].binding[1].descriptorType=VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER;
    sh.desc_set[1].singular=1;

    if (argc==2 && !strcmp(argv[1],"--retry")) {
        for (fail=1; fail<=3; fail++) {
            if (fail==2) av_max_alloc(1);
            int rc=ff_vk_shader_register_exec(&vk,p,&sh);
            av_max_alloc(SIZE_MAX);
            printf("failure %d %d %d %d\n",fail,rc,p->nb_reg_shd,live);
            need(rc==(fail==2?AVERROR(ENOMEM):AVERROR_EXTERNAL));
            if (p->nb_reg_shd || live) result=1;
        }
        fail=0;need(ff_vk_shader_register_exec(&vk,p,&sh)==0);
        if (p->nb_reg_shd!=1 || last_count!=12) result=1;
        if (!result) ff_vk_exec_bind_shader(&vk,&e,&sh);
    } else if (argc==2 && !strcmp(argv[1],"--capacity")) {
        sh.use_push=1;
        const int capacity=FF_ARRAY_ELEMS(p->reg_shd);
        for (int i=0; i<capacity; i++) need(ff_vk_shader_register_exec(&vk,p,&sh)==0);
        int rc=ff_vk_shader_register_exec(&vk,p,&sh);
        printf("registry %d %d %d\n",capacity,p->nb_reg_shd,rc);
        return p->nb_reg_shd!=capacity || rc!=AVERROR(ENOSPC);
    } else if (argc==2 && !strcmp(argv[1],"--reuse")) {
        need(ff_vk_shader_register_exec(&vk,p,&sh)==0 && last_count==12);
        pools[1].pool_size=2;
        need(ff_vk_shader_register_exec(&vk,&pools[1],&sh)==0);
        printf("second pool %d, shader demand %u\n",last_count,sh.desc_pool_size[0].descriptorCount);
        result=last_count!=8 || sh.desc_pool_size[0].descriptorCount!=4;
        close_pool(&pools[1]);
    } else {
        need(ff_vk_shader_register_exec(&vk,p,&sh)==0 && p->nb_reg_shd==1);
        need(ff_vk_shader_update_desc_buffer(&vk,&e,&sh,0,0,3,&buf,20,99,VK_FORMAT_UNDEFINED)==0);
        need(ff_vk_shader_update_img(&vk,&e,&sh,1,1,2,views[0],VK_IMAGE_LAYOUT_GENERAL,H(VkSampler,6))==0);
        ff_vk_exec_bind_shader(&vk,&e,&sh);
        vk.extensions|=FF_VK_EXT_SHADER_OBJECT;e.idx=2;
        ff_vk_exec_bind_shader(&vk,&e,&sh);
        ff_vk_exec_bind_shader(&vk,&e,&absent);
        single=sh;single.use_push=1;single.nb_descriptor_sets=1;
        single.desc_set[0].binding[1].descriptorType=VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER;
        need(ff_vk_shader_register_exec(&vk,p,&single)==0);
        ff_vk_exec_bind_shader(&vk,&e,&single);
        ff_vk_shader_update_img_array(&vk,&e,&single,&picture,views,0,1,VK_IMAGE_LAYOUT_GENERAL,H(VkSampler,6));
        frames.sw_format=AV_PIX_FMT_NONE;
        ff_vk_shader_update_img_array(&vk,&e,&single,&picture,NULL,0,1,VK_IMAGE_LAYOUT_GENERAL,VK_NULL_HANDLE);
        ff_vk_shader_update_push_const(&vk,&e,&single,VK_SHADER_STAGE_COMPUTE_BIT,4,sizeof(data),data);
    }
    close_pool(p);need(live==0);
    return result || ferror(stdout);
}
