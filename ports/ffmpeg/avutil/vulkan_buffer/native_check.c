/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200112L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/vulkan.h"

static void need(int ok) { if(!ok) abort(); }
static void aligned_free(void *opaque, uint8_t *p) { free(p); }

static void host_import(FFVulkanContext *s)
{
    if (!(s->extensions & FF_VK_EXT_EXTERNAL_HOST_MEMORY) || !s->vkfn.GetMemoryHostPointerPropertiesEXT ||
        !s->hprops.minImportedHostPointerAlignment) {
        puts("host-import unavailable");
        return;
    }
    size_t alignment = s->hprops.minImportedHostPointerAlignment;
    if (alignment < s->props.properties.limits.minMemoryMapAlignment)
        alignment = s->props.properties.limits.minMemoryMapAlignment;
    if (alignment < sizeof(void *)) alignment = sizeof(void *);
    size_t capacity = FFALIGN(4048,alignment);
    void *mem = NULL;
    need(posix_memalign(&mem,alignment,capacity)==0);
    AVBufferRef *src = av_buffer_create(mem,capacity,aligned_free,NULL,0), *out=NULL;
    need(src!=NULL);
    memset(src->data,0x7a,capacity);
    int rc = ff_vk_host_map_buffer(s,&out,src->data+37,src,VK_BUFFER_USAGE_TRANSFER_SRC_BIT);
    printf("host-import %d %d\n",rc,av_buffer_get_ref_count(src));
    if(!rc){
        FFVkBuffer *b=(FFVkBuffer*)out->data;
        need(b->mapped_mem==src->data+37 && b->mapped_mem[0]==0x7a && b->host_ref!=NULL);
        b->mapped_mem[3]=0x35;
        need(src->data[40]==0x35 && ff_vk_flush_buffer(s,b,0,VK_WHOLE_SIZE,1)==0);
        printf("imported %zu %zu %d\n",b->virtual_offset,b->size,b->address==b->virtual_offset);
    }
    av_buffer_unref(&out);
    need(av_buffer_get_ref_count(src)==1);
    av_buffer_unref(&src);
}
static int device_addresses(const AVVulkanDeviceContext *dev)
{
    for (const VkBaseInStructure *p=dev->device_features.pNext; p; p=p->pNext) {
        if (p->sType==VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES)
            return ((const VkPhysicalDeviceVulkan12Features *)p)->bufferDeviceAddress;
        if (p->sType==VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_BUFFER_DEVICE_ADDRESS_FEATURES)
            return ((const VkPhysicalDeviceBufferDeviceAddressFeatures *)p)->bufferDeviceAddress;
    }
    return 0;
}
int main(void)
{
    AVBufferRef *dev=NULL,*ref=NULL;AVBufferPool *pool=NULL;
    FFVulkanContext ctx;FFVkBuffer storage[2]={{0}};
    FFVkBuffer *bs[]={storage,storage+1};uint8_t *mapped[2];
    need(av_hwdevice_ctx_create(&dev,AV_HWDEVICE_TYPE_VULKAN,NULL,NULL,0)==0);
    need(ff_vk_init(&ctx,NULL,dev,NULL)==0);
    puts(ctx.props.properties.deviceName);
    printf("alignment %zu %"PRIu64"\n",ctx.props.properties.limits.minMemoryMapAlignment,
           (uint64_t)ctx.hprops.minImportedHostPointerAlignment);
    for(int i=0;i<2;i++){
        size_t n=521+i*89;
        need(ff_vk_create_buf(&ctx,bs[i],n,NULL,NULL,VK_BUFFER_USAGE_TRANSFER_SRC_BIT|VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                              VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)==0);
        need(bs[i]->size==n && bs[i]->mem!=VK_NULL_HANDLE && bs[i]->buf!=VK_NULL_HANDLE);
    }
    need(ff_vk_map_buffers(&ctx,bs,mapped,2,1)==0);
    for(int i=0;i<2;i++){
        need(mapped[i]==bs[i]->mapped_mem);
        for(size_t j=0;j<bs[i]->size;j++) mapped[i][j]=(uint8_t)(9+i+j*31);
        need(ff_vk_flush_buffer(&ctx,bs[i],0,VK_WHOLE_SIZE,1)==0);
    }
    need(ff_vk_unmap_buffers(&ctx,bs,2,1)==0);
    need(ff_vk_map_buffers(&ctx,bs,NULL,2,1)==0);
    for(int i=0;i<2;i++){
        for(size_t j=0;j<bs[i]->size;j++) need(bs[i]->mapped_mem[j]==(uint8_t)(9+i+j*31));
        printf("data %d %zu %u %u\n",i,bs[i]->size,bs[i]->flags,bs[i]->mapped_mem[bs[i]->size-1]);
        ff_vk_free_buf(&ctx,bs[i]);need(bs[i]->buf==VK_NULL_HANDLE && !bs[i]->mapped_mem);
    }
    const size_t sizes[]={257,83,4099};
    for(int i=0;i<3;i++){
        need(ff_vk_get_pooled_buffer(&ctx,&pool,&ref,VK_BUFFER_USAGE_TRANSFER_SRC_BIT,NULL,sizes[i],
                                     VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT)==0);
        FFVkBuffer *b=(FFVkBuffer*)ref->data;
        need(b->mapped_mem && b->size>=sizes[i]);
        if(i==1) need(b->mapped_mem[3]==91);
        b->mapped_mem[3]=91;
        printf("pool %zu %u\n",b->size,b->flags);
        av_buffer_unref(&ref);
    }
    av_buffer_pool_uninit(&pool);
    if (device_addresses(ctx.hwctx) && ctx.vkfn.GetBufferDeviceAddress) {
        FFVkBuffer addressable = {0};
        need(ff_vk_create_buf(&ctx,&addressable,411,NULL,NULL,
                              VK_BUFFER_USAGE_TRANSFER_SRC_BIT|VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT,0)==0);
        need(addressable.address != 0);
        puts("device-address available");
        ff_vk_free_buf(&ctx,&addressable);
    }
    host_import(&ctx);
    ff_vk_uninit(&ctx);av_buffer_unref(&dev);
    return ferror(stdout);
}
