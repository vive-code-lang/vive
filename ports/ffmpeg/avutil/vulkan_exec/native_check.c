/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"

static void need(int value) { if (!value) abort(); }

int main(void)
{
    AVBufferRef *dev=NULL, *frames=NULL, *hold=NULL;
    AVFrame *picture=av_frame_alloc(), *sw=av_frame_alloc(), *alias=NULL;
    FFVulkanContext s;
    FFVkExecPool pool={0};
    FFVkBuffer out={0};
    VkSemaphore binary[2], mirrored;
    uint64_t timeline=0;
    VkSemaphoreCreateInfo seminfo={.sType=VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO};
    need(av_hwdevice_ctx_create(&dev,AV_HWDEVICE_TYPE_VULKAN,NULL,NULL,0)==0);
    frames=av_hwframe_ctx_alloc(dev);need(frames && picture && sw);
    AVHWFramesContext *f=(AVHWFramesContext*)frames->data;
    f->format=AV_PIX_FMT_VULKAN;f->sw_format=AV_PIX_FMT_NV12;f->width=16;f->height=12;
    need(av_hwframe_ctx_init(frames)==0 && av_hwframe_get_buffer(frames,picture,0)==0);
    need(ff_vk_init(&s,NULL,NULL,frames)==0);
    AVVulkanDeviceQueueFamily *q=ff_vk_qf_find(&s,VK_QUEUE_COMPUTE_BIT,0);
    need(q && ff_vk_exec_pool_init(&s,q,&pool,3,0,VK_QUERY_TYPE_TIMESTAMP,0,NULL)==0);
    puts(s.props.properties.deviceName);
    for(int i=0;i<3;i++)printf("queue %d %d %u\n",pool.contexts[i].qf,pool.contexts[i].qi,pool.contexts[i].idx);
    FFVkExecContext *first=ff_vk_exec_get(&s,&pool), *second=ff_vk_exec_get(&s,&pool);
    need(ff_vk_exec_get(&s,&pool)->idx==2 && ff_vk_exec_get(&s,&pool)==first);
    need(ff_vk_create_buf(&s,&out,128,NULL,NULL,VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                          VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)==0);
    for(int i=0;i<2;i++)need(s.vkfn.CreateSemaphore(s.hwctx->act_dev,&seminfo,s.hwctx->alloc,&binary[i])==VK_SUCCESS);
    sw->format=AV_PIX_FMT_GRAY8;sw->width=4;sw->height=2;
    need(av_frame_get_buffer(sw,1)==0);
    hold=av_buffer_alloc(13);need(hold!=NULL);
    alias=av_frame_clone(picture);need(alias!=NULL);
    need(ff_vk_exec_start(&s,first)==0);
    AVBufferRef *deps[]={NULL,hold};
    need(ff_vk_exec_add_dep_buf(&s,first,deps,2,1)==0 && ff_vk_exec_add_dep_sw_frame(&s,first,sw)==0);
    need(ff_vk_exec_add_dep_frame(&s,first,picture,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT)==0);
    need(ff_vk_exec_add_dep_frame(&s,first,alias,VK_PIPELINE_STAGE_2_TOP_OF_PIPE_BIT,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT)==1);
    need(ff_vk_exec_mirror_sem_value(&s,first,&mirrored,&timeline,picture)==0);
    uint64_t before=timeline;
    need(ff_vk_exec_add_dep_bool_sem(&s,first,binary,2,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,0)==0);
    VkImageMemoryBarrier2 barriers[AV_NUM_DATA_POINTERS];int nb=0;
    ff_vk_frame_barrier(&s,first,picture,barriers,&nb,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
                        VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,VK_ACCESS_2_MEMORY_READ_BIT,VK_IMAGE_LAYOUT_GENERAL,q->idx);
    VkBufferMemoryBarrier2 host={.sType=VK_STRUCTURE_TYPE_BUFFER_MEMORY_BARRIER_2,.srcStageMask=VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT,
        .srcAccessMask=VK_ACCESS_2_TRANSFER_WRITE_BIT,.dstStageMask=VK_PIPELINE_STAGE_2_HOST_BIT,.dstAccessMask=VK_ACCESS_2_HOST_READ_BIT,
        .srcQueueFamilyIndex=VK_QUEUE_FAMILY_IGNORED,.dstQueueFamilyIndex=VK_QUEUE_FAMILY_IGNORED,.buffer=out.buf,.size=VK_WHOLE_SIZE};
    VkDependencyInfo dep={.sType=VK_STRUCTURE_TYPE_DEPENDENCY_INFO,.imageMemoryBarrierCount=nb,.pImageMemoryBarriers=barriers,
        .bufferMemoryBarrierCount=1,.pBufferMemoryBarriers=&host};
    s.vkfn.CmdFillBuffer(first->buf,out.buf,0,128,0x962ba145);
    s.vkfn.CmdPipelineBarrier2(first->buf,&dep);
    need(ff_vk_exec_submit(&s,first)==0);
    AVVkFrame *vkf=(AVVkFrame*)picture->data[0];
    need(timeline==before+1 && mirrored==vkf->sem[0] && vkf->sem_value[0]==timeline);
    printf("submitted %d %d %d %d\n",nb,first->nb_frame_deps,first->sem_sig_cnt,av_buffer_get_ref_count(hold));
    need(ff_vk_exec_start(&s,second)==0);
    need(ff_vk_exec_add_dep_bool_sem(&s,second,binary,2,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,1)==0);
    need(ff_vk_exec_add_dep_wait_sem(&s,second,mirrored,timeline,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT)==0);
    need(ff_vk_exec_submit(&s,second)==0);
    ff_vk_exec_wait(&s,second);
    ff_vk_exec_wait(&s,first);
    need(av_buffer_get_ref_count(hold)==1 && av_buffer_get_ref_count(sw->buf[0])==1);
    need(ff_vk_map_buffer(&s,&out,NULL,1)==0);
    for(int i=0;i<32;i++){uint32_t v;memcpy(&v,out.mapped_mem+i*4,4);need(v==0x962ba145);}
    printf("completed %d %d %d %d\n",av_buffer_get_ref_count(hold),first->nb_frame_deps,second->sem_wait_cnt,32);
    ff_vk_free_buf(&s,&out);ff_vk_exec_pool_free(&s,&pool);
    ff_vk_uninit(&s);av_frame_free(&alias);av_frame_free(&picture);av_frame_free(&sw);
    av_buffer_unref(&hold);av_buffer_unref(&frames);av_buffer_unref(&dev);
    return ferror(stdout);
}
