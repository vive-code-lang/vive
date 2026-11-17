/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* A Vulkan ABI callback fixture: it records descriptor chains, memory ownership
 * and error ordering without manufacturing real driver failures. */
#define _POSIX_C_SOURCE 200112L
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/vulkan.h"

enum operation { NONE, CREATE, ALLOCATE, BIND, MAP, FLUSH, INVALIDATE, HOST };
static struct {
    enum operation fail;
    int trigger, calls, prefer, require, available, cutoff, nextbuf, nextmem, count;
    unsigned char backing[512];
} driver;
static FFVulkanContext ctx;
static AVVulkanDeviceContext dev;
static const AVClass cl={.class_name="buffer-fixture",.item_name=av_default_item_name,.version=LIBAVUTIL_VERSION_INT};
static void need(int ok) { if(!ok) abort(); }
static void fault(enum operation k, int n) { driver.fail=k;driver.trigger=n;driver.calls=0; }
static VkResult result(enum operation k) { return k==driver.fail && ++driver.calls==driver.trigger ? VK_ERROR_DEVICE_LOST : VK_SUCCESS; }
static void chain(const void *start)
{
    const VkBaseInStructure *c=start;
    putchar('[');
    for (;c;c=c->pNext) {
        printf(" %d",c->sType);
        if(c->sType==VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO) printf(":%u",((const VkMemoryAllocateFlagsInfo*)c)->flags);
        if(c->sType==VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO) printf(":%d",(int)(uintptr_t)((const VkMemoryDedicatedAllocateInfo*)c)->buffer);
        if(c->sType==VK_STRUCTURE_TYPE_IMPORT_MEMORY_HOST_POINTER_INFO_EXT){
            const VkImportMemoryHostPointerInfoEXT *i=(const void*)c;
            printf(":%d:%d",i->handleType,(int)((uintptr_t)i->pHostPointer%4096));
        }
    }
    puts(" ]");
}
static VKAPI_ATTR VkResult VKAPI_CALL make_buffer(VkDevice d,const VkBufferCreateInfo *i,const VkAllocationCallbacks *a,VkBuffer *out)
{
    printf("create %d %llu %u %d ",i->sType,(unsigned long long)i->size,i->usage,i->sharingMode);chain(i->pNext);
    VkResult r=result(CREATE);if(!r)*out=(VkBuffer)(uintptr_t)++driver.nextbuf;return r;
}
static VKAPI_ATTR void VKAPI_CALL get_req(VkDevice d,const VkBufferMemoryRequirementsInfo2 *in,VkMemoryRequirements2 *out)
{
    VkMemoryDedicatedRequirements *p=out->pNext;
    printf("requires %d %d %d %d\n",(int)(uintptr_t)in->buffer,in->sType,out->sType,p->sType);
    out->memoryRequirements=(VkMemoryRequirements){.size=2048,.alignment=128,.memoryTypeBits=driver.available};
    p->prefersDedicatedAllocation=driver.prefer;p->requiresDedicatedAllocation=driver.require;
}
static VKAPI_ATTR VkResult VKAPI_CALL mem_alloc(VkDevice d,const VkMemoryAllocateInfo *i,const VkAllocationCallbacks *a,VkDeviceMemory *out)
{
    printf("allocate %u %llu ",i->memoryTypeIndex,(unsigned long long)i->allocationSize);chain(i->pNext);
    VkResult r=result(ALLOCATE);if(!r)*out=(VkDeviceMemory)(uintptr_t)++driver.nextmem;return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL bind_buffer(VkDevice d,VkBuffer b,VkDeviceMemory mem,VkDeviceSize offset)
{
    printf("bind %d %d %llu\n",(int)(uintptr_t)b,(int)(uintptr_t)mem,(unsigned long long)offset);
    if(driver.cutoff) av_max_alloc(1);
    return result(BIND);
}
static VKAPI_ATTR VkDeviceAddress VKAPI_CALL address(VkDevice d,const VkBufferDeviceAddressInfo *i)
{
    printf("address %d %d\n",i->sType,(int)(uintptr_t)i->buffer);return 0xa00000;
}
static VKAPI_ATTR void VKAPI_CALL destroy(VkDevice d,VkBuffer v,const VkAllocationCallbacks *a)
{printf("destroy %d\n",(int)(uintptr_t)v);}
static VKAPI_ATTR void VKAPI_CALL release(VkDevice d,VkDeviceMemory v,const VkAllocationCallbacks *a)
{printf("release %d\n",(int)(uintptr_t)v);}
static VKAPI_ATTR VkResult VKAPI_CALL map(VkDevice d,VkDeviceMemory mem,VkDeviceSize offset,VkDeviceSize size,VkMemoryMapFlags flags,void **out)
{
    printf("map %d %llu %llu %u\n",(int)(uintptr_t)mem,(unsigned long long)offset,(unsigned long long)size,flags);
    VkResult r=result(MAP);if(!r)*out=driver.backing+((uintptr_t)mem%sizeof(driver.backing));return r;
}
static VKAPI_ATTR void VKAPI_CALL unmap(VkDevice d,VkDeviceMemory mem) { printf("unmap %d\n",(int)(uintptr_t)mem); }
static VkResult sync_ranges(uint32_t n,const VkMappedMemoryRange *r,enum operation op)
{
    driver.count=n;printf("sync %d %u",op,n);
    for(unsigned i=0;i<n;i++){
        need(r[i].sType==VK_STRUCTURE_TYPE_MAPPED_MEMORY_RANGE && !r[i].pNext);
        printf(" %d:%llu:%llu",(int)(uintptr_t)r[i].memory,(unsigned long long)r[i].offset,(unsigned long long)r[i].size);
    }
    putchar('\n');return result(op);
}
static VKAPI_ATTR VkResult VKAPI_CALL flush(VkDevice d,uint32_t n,const VkMappedMemoryRange *r){return sync_ranges(n,r,FLUSH);}
static VKAPI_ATTR VkResult VKAPI_CALL invalidate(VkDevice d,uint32_t n,const VkMappedMemoryRange *r){return sync_ranges(n,r,INVALIDATE);}
static VKAPI_ATTR VkResult VKAPI_CALL host_props(VkDevice d,VkExternalMemoryHandleTypeFlagBits type,const void *p,VkMemoryHostPointerPropertiesEXT *props)
{
    printf("host-props %d %d %d\n",type,(int)((uintptr_t)p%4096),props->sType);
    props->memoryTypeBits=driver.available;return result(HOST);
}
static void setup(void)
{
    ctx.class=&cl;ctx.hwctx=&dev;
    ctx.vkfn.CreateBuffer=make_buffer;ctx.vkfn.GetBufferMemoryRequirements2=get_req;ctx.vkfn.AllocateMemory=mem_alloc;
    ctx.vkfn.BindBufferMemory=bind_buffer;ctx.vkfn.GetBufferDeviceAddress=address;ctx.vkfn.DestroyBuffer=destroy;
    ctx.vkfn.FreeMemory=release;ctx.vkfn.MapMemory=map;ctx.vkfn.UnmapMemory=unmap;ctx.vkfn.FlushMappedMemoryRanges=flush;
    ctx.vkfn.InvalidateMappedMemoryRanges=invalidate;ctx.vkfn.GetMemoryHostPointerPropertiesEXT=host_props;
    ctx.props.properties.limits.minMemoryMapAlignment=64;ctx.hprops.minImportedHostPointerAlignment=4096;
    ctx.mprops.memoryTypeCount=4;ctx.mprops.memoryTypes[0].propertyFlags=VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT;
    ctx.mprops.memoryTypes[1].propertyFlags=VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT;
    ctx.mprops.memoryTypes[2].propertyFlags=VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    driver.available=15;av_log_set_level(AV_LOG_QUIET);
}

static void allocation(void)
{
    VkBaseInStructure external={.sType=VK_STRUCTURE_TYPE_APPLICATION_INFO};
    static const struct {unsigned bits, wanted;} cases[]={{15,0},{14,UINT32_MAX},{7,6},{8,UINT32_MAX},{1,2},{0,0},{8,0}};
    for(unsigned i=0;i<sizeof(cases)/sizeof(*cases);i++){
        VkMemoryRequirements req={.size=195,.alignment=32,.memoryTypeBits=cases[i].bits};
        VkMemoryPropertyFlagBits flags=128;VkDeviceMemory mem=VK_NULL_HANDLE;
        int rc=ff_vk_alloc_mem(&ctx,&req,cases[i].wanted,&external,&flags,&mem);
        printf("selection %d %u %d\n",rc,flags,mem!=VK_NULL_HANDLE);
    }
    for(int k=0;k<8;k++){
        FFVkBuffer b={.flags=128,.size=13};driver.prefer=k&1;driver.require=k==2;
        fault(k==3?CREATE:k==4?ALLOCATE:k==5?BIND:NONE,1);
        VkBufferUsageFlags usage=VK_BUFFER_USAGE_TRANSFER_SRC_BIT | ((k&1)?VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT:0);
        size_t request = k==7 ? SIZE_MAX-3 : 67;
        int rc=ff_vk_create_buf(&ctx,&b,request,&external,&external,usage,k==6?0:VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT);
        printf("created %d %d %d %d %zu %u %llu\n",k,rc,b.buf!=VK_NULL_HANDLE,b.mem!=VK_NULL_HANDLE,b.size,b.flags,(unsigned long long)b.address);
        ff_vk_free_buf(&ctx,&b);
        printf("cleared %d %d %zu %u\n",b.buf==VK_NULL_HANDLE,b.mem==VK_NULL_HANDLE,b.size,b.flags);
    }
    fault(NONE,0);
    ff_vk_free_buf(&ctx,NULL);
}
static void batches(int n,int wide)
{
    FFVkBuffer *storage=calloc(n,sizeof(*storage));
    FFVkBuffer **buffers=calloc(n,sizeof(*buffers));
    uint8_t **output=calloc(n,sizeof(*output));
    need(storage && buffers && output);
    for(int i=0;i<n;i++){
        buffers[i]=storage+i;storage[i].mem=(VkDeviceMemory)(uintptr_t)(70+i);
        if(!wide && i%3==1)storage[i].flags=VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    }
    for(int k=0;k<(wide?1:4);k++){
        for(int i=0;i<n;i++){storage[i].mapped_mem=NULL;output[i]=driver.backing+7;}
        fault(k==1?MAP:k==2?INVALIDATE:NONE,k==1?2:1);
        int rc=ff_vk_map_buffers(&ctx,buffers,output,n,1);
        printf("maps %d %d %d %d %d\n",k,rc,output[0]==storage[0].mapped_mem,output[1]==storage[1].mapped_mem,driver.count);
        if(wide)need(rc==0 && driver.count==n);
        fault(k==3?FLUSH:NONE,1);
        rc=ff_vk_unmap_buffers(&ctx,buffers,n,1);
        printf("unmaps %d %d %d %d\n",k,rc,storage[0].mapped_mem==NULL,storage[n-1].mapped_mem==NULL);
    }
    if(wide){
        av_max_alloc(1);
        int rc=ff_vk_unmap_buffers(&ctx,buffers,n,1);
        av_max_alloc(INT_MAX);
        need(rc==AVERROR(ENOMEM));
    }else{
        fault(INVALIDATE,1);
        printf("single %d\n",ff_vk_flush_buffer(&ctx,&storage[0],64,192,0));
        printf("coherent %d\n",ff_vk_flush_buffer(&ctx,&storage[1],1,31,1));
        storage[0].host_ref=(AVBufferRef *)(uintptr_t)1;
        printf("host %d\n",ff_vk_flush_buffer(&ctx,&storage[0],1,31,1));
        fault(NONE,0);
    }
    free(output);free(buffers);free(storage);
}
static void pooled(void)
{
    AVBufferPool *pool=NULL;AVBufferRef *r=NULL;
    const size_t sizes[]={71,39,615,615,920,1230};
    for(unsigned i=0;i<sizeof(sizes)/sizeof(*sizes);i++){
        fault(i==2?MAP:i==4?BIND:NONE,1);
        int rc=ff_vk_get_pooled_buffer(&ctx,&pool,&r,VK_BUFFER_USAGE_TRANSFER_DST_BIT,NULL,sizes[i],VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT);
        FFVkBuffer *b=r?(FFVkBuffer*)r->data:NULL;
        printf("pool %u %d %zu %d %d\n",i,rc,b?b->size:0,b&&b->mapped_mem,b!=NULL);
        av_buffer_unref(&r);
    }
    fault(NONE,0);
    av_buffer_pool_uninit(&pool);
    av_max_alloc(1);
    int rc=ff_vk_get_pooled_buffer(&ctx,&pool,&r,0,NULL,23,0);
    av_max_alloc(INT_MAX);
    printf("pool-refusal %d %d %d\n",rc,r!=NULL,pool!=NULL);
}
static void free_aligned(void *unused,uint8_t *p){free(p);}
static void imports(void)
{
    void *aligned=NULL;need(posix_memalign(&aligned,4096,8192)==0);
    AVBufferRef *orig=av_buffer_create(aligned,911,free_aligned,NULL,0);
    need(orig!=NULL);
    for(int k=0;k<9;k++){
        AVBufferRef *out=NULL;driver.available=k==1?0:15;
        fault(k==0?HOST:k==2?ALLOCATE:k==3?CREATE:k==4?BIND:NONE,1);
        driver.cutoff=k==5;
        int rc=ff_vk_host_map_buffer(&ctx,&out,orig->data+37,orig,
                                      VK_BUFFER_USAGE_TRANSFER_SRC_BIT | (k==7?VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT:0));
        av_max_alloc(INT_MAX);driver.cutoff=0;
        printf("imported %d %d %d",k,rc,av_buffer_get_ref_count(orig));
        if(out){
            FFVkBuffer *b=(FFVkBuffer*)out->data;
            printf(" %d %d %zu %zu %u %llu",b->host_ref!=NULL,b->mapped_mem==orig->data+37,b->virtual_offset,b->size,b->flags,(unsigned long long)b->address);
        }
        putchar('\n');av_buffer_unref(&out);need(av_buffer_get_ref_count(orig)==1);
    }
    av_buffer_unref(&orig);fault(NONE,0);
}
int main(int argc,char **argv)
{
    setup();
    if(argc>1 && !strcmp(argv[1],"--wide")){batches(97,1);return 0;}
    allocation();batches(4,0);pooled();imports();
    return ferror(stdout);
}
