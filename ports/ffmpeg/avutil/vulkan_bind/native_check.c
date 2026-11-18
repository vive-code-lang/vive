/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"

static void need(int ok) { if (!ok) abort(); }

static void run(FFVulkanContext *s, const char *spirv, size_t len, int mode)
{
    FFVulkanShader sh = { 0 };
    FFVkExecPool pool = { 0 };
    FFVkBuffer output = { 0 };
    AVVulkanDeviceQueueFamily *q = ff_vk_qf_find(s, VK_QUEUE_COMPUTE_BIT, 0);
    uint64_t ext = s->extensions;
    VkDeviceSize stride = FFMAX(4, s->props.properties.limits.minStorageBufferOffsetAlignment);
    const int singular = mode == 1;
    if (mode < 2) s->extensions &= ~FF_VK_EXT_PUSH_DESCRIPTOR;
    need(q && ff_vk_exec_pool_init(s,q,&pool,3,0,VK_QUERY_TYPE_TIMESTAMP,0,NULL)==0);
    need(ff_vk_shader_init(s,&sh,"write_word",VK_SHADER_STAGE_COMPUTE_BIT,NULL,0,1,1,1,0)==0);
    sh.nb_descriptor_sets=1; sh.desc_set[0].nb_bindings=1; sh.desc_set[0].singular=singular;
    sh.desc_set[0].binding[0]=(VkDescriptorSetLayoutBinding){ .binding=0, .descriptorCount=1,
        .descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .stageFlags=VK_SHADER_STAGE_COMPUTE_BIT };
    sh.nb_desc_pool_size=1; sh.desc_pool_size[0]=(VkDescriptorPoolSize){ VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,1 };
    need(ff_vk_shader_add_push_const(&sh,0,4,VK_SHADER_STAGE_COMPUTE_BIT)==0);
    need(ff_vk_shader_link(s,&sh,spirv,len,"main")==0);
    need(ff_vk_shader_register_exec(s,&pool,&sh)==0);
    need(ff_vk_create_buf(s,&output,4*stride,NULL,NULL,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                          VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)==0);
    output.virtual_offset=stride;
    printf("mode %d push %d\n",mode,sh.use_push);
    for (int i=0; i<3; i++) {
        FFVkExecContext *e=ff_vk_exec_get(s,&pool);
        uint32_t value=0xcbe40000u+i+16*mode, got;
        VkDeviceSize offset=singular ? 0 : i*stride;
        need(ff_vk_exec_start(s,e)==0);
        if (!singular || !i)
            need(ff_vk_shader_update_desc_buffer(s,e,&sh,0,0,0,&output,offset,sizeof(value),VK_FORMAT_UNDEFINED)==0);
        ff_vk_exec_bind_shader(s,e,&sh);
        ff_vk_shader_update_push_const(s,e,&sh,VK_SHADER_STAGE_COMPUTE_BIT,0,sizeof(value),&value);
        s->vkfn.CmdDispatch(e->buf,1,1,1);
        VkBufferMemoryBarrier2 b={ .sType=VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER_2,
            .srcStageMask=VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT,.srcAccessMask=VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT,
            .dstStageMask=VK_PIPELINE_STAGE_2_HOST_BIT,.dstAccessMask=VK_ACCESS_2_HOST_READ_BIT,
            .srcQueueFamilyIndex=VK_QUEUE_FAMILY_IGNORED,.dstQueueFamilyIndex=VK_QUEUE_FAMILY_IGNORED,
            .buffer=output.buf,.size=VK_WHOLE_SIZE };
        VkDependencyInfo d={ .sType=VK_STRUCTURE_TYPE_DEPENDENCY_INFO,.bufferMemoryBarrierCount=1,.pBufferMemoryBarriers=&b };
        s->vkfn.CmdPipelineBarrier2(e->buf,&d);
        need(ff_vk_exec_submit(s,e)==0);
        ff_vk_exec_wait(s,e);
        need(ff_vk_map_buffer(s,&output,NULL,1)==0);
        memcpy(&got,output.mapped_mem+stride+offset,sizeof(got));
        printf("context %u value %08"PRIx32"\n",e->idx,got);
        need(got==value);
        need(ff_vk_unmap_buffer(s,&output,0)==0);
    }
    ff_vk_exec_pool_free(s,&pool);
    ff_vk_free_buf(s,&output);
    ff_vk_shader_free(s,&sh);
    s->extensions=ext;
}

int main(void)
{
    AVBufferRef *dev=NULL;
    FFVulkanContext s;
    const char *path=getenv("VIVE_VKBIND_SHADER");
    FILE *file=path ? fopen(path,"rb") : NULL;
    if (!file) { fputs("Set VIVE_VKBIND_SHADER to the assembled write_word.spvasm.\n",stderr); return 2; }
    need(fseek(file,0,SEEK_END)==0);
    long size=ftell(file); need(size>0 && fseek(file,0,SEEK_SET)==0);
    char *spirv=av_malloc(size);need(spirv && fread(spirv,1,size,file)==(size_t)size);fclose(file);
    need(av_hwdevice_ctx_create(&dev,AV_HWDEVICE_TYPE_VULKAN,NULL,NULL,0)==0 && ff_vk_init(&s,NULL,dev,NULL)==0);
    puts(s.props.properties.deviceName);
    run(&s,spirv,size,0);
    run(&s,spirv,size,1);
    if (s.extensions&FF_VK_EXT_PUSH_DESCRIPTOR) run(&s,spirv,size,2);
    av_free(spirv);ff_vk_uninit(&s);av_buffer_unref(&dev);
    return ferror(stdout);
}
