/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Exercise FFmpeg's real registered frame pool against typed Vulkan callbacks. */
#include <stdio.h>
#include <inttypes.h>
#include "trace_provider.c"

#define HANDLE(T, value) ((T)(uintptr_t)(value))
static const uint64_t test_modifier = UINT64_C(0x100001234);
static int cases;
static const VkFormatFeatureFlags2 baseline = VK_FORMAT_FEATURE_2_SAMPLED_IMAGE_BIT |
    VK_FORMAT_FEATURE_2_TRANSFER_SRC_BIT | VK_FORMAT_FEATURE_2_TRANSFER_DST_BIT | VK_FORMAT_FEATURE_2_STORAGE_IMAGE_BIT;
static VkFormatFeatureFlags2 fixture_features;

static void VKAPI_CALL properties(VkPhysicalDevice dev, VkFormat fmt, VkFormatProperties2 *p)
{
    VkBaseOutStructure *header = p->pNext;
    if (header->sType == VK_STRUCTURE_TYPE_FORMAT_PROPERTIES_3) {
        VkFormatProperties3 *f = p->pNext;
        event("features"); printf("(%u)", fmt);
        f->linearTilingFeatures = f->optimalTilingFeatures = refuse_formats ? 0 : fixture_features;
    } else {
        VkDrmFormatModifierPropertiesListEXT *list = p->pNext;
        event("modifier-list"); printf("(%u,%d)", fmt, !!list->pDrmFormatModifierProperties);
        if (list->pDrmFormatModifierProperties) {
            list->pDrmFormatModifierProperties[0] = (VkDrmFormatModifierPropertiesEXT){ .drmFormatModifier=0x87,.drmFormatModifierPlaneCount=2 };
            list->pDrmFormatModifierProperties[1] = (VkDrmFormatModifierPropertiesEXT){
                .drmFormatModifier=test_modifier+bad_modifier,.drmFormatModifierPlaneCount=3,
                .drmFormatModifierTilingFeatures=VK_FORMAT_FEATURE_TRANSFER_SRC_BIT };
        }
        list->drmFormatModifierCount = 2;
    }
}
static VkResult VKAPI_CALL get_modifier(VkDevice dev,VkImage image,VkImageDrmFormatModifierPropertiesEXT *m)
{
    int fail=event("get-modifier"); printf("(%zu)", (size_t)image);
    m->drmFormatModifier=test_modifier;
    return fail ? VK_ERROR_FORMAT_NOT_SUPPORTED : VK_SUCCESS;
}
static VkResult VKAPI_CALL query_export(VkPhysicalDevice dev,const VkPhysicalDeviceImageFormatInfo2 *in,VkImageFormatProperties2 *out)
{
    const VkPhysicalDeviceExternalImageFormatInfo *e=in->pNext;
    const VkPhysicalDeviceImageDrmFormatModifierInfoEXT *m=e ? e->pNext : NULL;
    VkExternalImageFormatProperties *props=out->pNext;
    int fail=event("export-query");
    printf("(%u,%u,%u,%u,%u,%u,%u,%"PRIu64")",in->format,in->tiling,in->usage,in->flags,e ? e->handleType : 0,
           m ? m->queueFamilyIndexCount : 0,m ? m->sharingMode : 0,m ? m->drmFormatModifier : UINT64_MAX);
    if (fail || (m && m->drmFormatModifier==0x87)) return VK_ERROR_FORMAT_NOT_SUPPORTED;
    props->externalMemoryProperties.compatibleHandleTypes = e ? e->handleType | VK_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_FD_BIT : 0;
    return VK_SUCCESS;
}
static void chain(const void *p)
{
    for(const VkBaseInStructure *h=p;h;h=h->pNext){
        printf("/%d",h->sType);
        if(h->sType==VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_IMAGE_CREATE_INFO)
            printf("=%u",((const VkExternalMemoryImageCreateInfo*)h)->handleTypes);
        if(h->sType==VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO)
            printf("=%zu",(size_t)((const VkMemoryDedicatedAllocateInfo*)h)->image);
        if(h->sType==VK_STRUCTURE_TYPE_EXPORT_MEMORY_ALLOCATE_INFO)
            printf("=%u",((const VkExportMemoryAllocateInfo*)h)->handleTypes);
        if(h->sType==VK_STRUCTURE_TYPE_EXPORT_SEMAPHORE_CREATE_INFO)
            printf("=%u",((const VkExportSemaphoreCreateInfo*)h)->handleTypes);
        if(h->sType==VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO)
            printf("=%u/%"PRIu64,((const VkSemaphoreTypeCreateInfo*)h)->semaphoreType,((const VkSemaphoreTypeCreateInfo*)h)->initialValue);
    }
}
static VkResult VKAPI_CALL make_image(VkDevice d, const VkImageCreateInfo *i,const VkAllocationCallbacks *a,VkImage *img)
{
    int fail=event("image");
    printf("(%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u",i->format,i->extent.width,i->extent.height,i->extent.depth,
           i->imageType,i->mipLevels,i->arrayLayers,i->flags,i->usage,i->tiling,i->samples,i->sharingMode,i->initialLayout);
    for(unsigned j=0;j<i->queueFamilyIndexCount;j++) printf(",q%u",i->pQueueFamilyIndices[j]);
    chain(i->pNext); printf(")");
    if(fail) return VK_ERROR_OUT_OF_DEVICE_MEMORY;
    *img=HANDLE(VkImage,101+images++); return VK_SUCCESS;
}
static VkResult VKAPI_CALL make_sem(VkDevice d,const VkSemaphoreCreateInfo *i,const VkAllocationCallbacks *a,VkSemaphore *sem)
{
    int fail=event("semaphore"); chain(i->pNext);
    if(fail) return VK_ERROR_OUT_OF_DEVICE_MEMORY;
    *sem=HANDLE(VkSemaphore,201+sems++); return VK_SUCCESS;
}
static void VKAPI_CALL requirements(VkDevice d,const VkImageMemoryRequirementsInfo2 *in,VkMemoryRequirements2 *out)
{
    VkMemoryDedicatedRequirements *ded=out->pNext;
    event("requirements"); printf("(%zu)",(size_t)in->image);
    out->memoryRequirements=(VkMemoryRequirements){.size=UINT64_C(0x100000003)+(size_t)in->image,.alignment=64,.memoryTypeBits=unavailable_memory ? 1 : 0xf};
    ded->prefersDedicatedAllocation=((size_t)in->image%3)==0;
    ded->requiresDedicatedAllocation=((size_t)in->image%3)==1;
}
static VkResult VKAPI_CALL allocate(VkDevice d,const VkMemoryAllocateInfo *in,const VkAllocationCallbacks *a,VkDeviceMemory *out)
{
    int fail=event("alloc-memory");
    printf("(%u,%"PRIu64,in->memoryTypeIndex,in->allocationSize);chain(in->pNext);printf(")");
    if(fail) return VK_ERROR_OUT_OF_DEVICE_MEMORY;
    *out=HANDLE(VkDeviceMemory,301+allocations++);return VK_SUCCESS;
}
static VkResult VKAPI_CALL bind(VkDevice d,uint32_t n,const VkBindImageMemoryInfo *b)
{
    int fail=event("bind");printf("(%u",n);
    for(unsigned j=0;j<n;j++)printf(",%zu/%zu/%"PRIu64"/%d",(size_t)b[j].image,(size_t)b[j].memory,b[j].memoryOffset,!!b[j].pNext);
    printf(")");return fail ? VK_ERROR_OUT_OF_DEVICE_MEMORY : VK_SUCCESS;
}
static VkResult VKAPI_CALL wait_sem(VkDevice d,const VkSemaphoreWaitInfo *i,uint64_t timeout)
{
    int fail=event("wait");printf("(%u,%"PRIu64,i->semaphoreCount,timeout);
    for(unsigned j=0;j<i->semaphoreCount;j++)printf(",%zu/%"PRIu64,(size_t)i->pSemaphores[j],i->pValues[j]);
    printf(")");return fail ? VK_TIMEOUT : VK_SUCCESS;
}
static void VKAPI_CALL free_mem(VkDevice d,VkDeviceMemory m,const VkAllocationCallbacks *a)
{event("free-memory");printf("(%zu)",(size_t)m);}
static void VKAPI_CALL free_image(VkDevice d,VkImage i,const VkAllocationCallbacks *a)
{event("free-image");printf("(%zu)",(size_t)i);}
static void VKAPI_CALL free_sem(VkDevice d,VkSemaphore s,const VkAllocationCallbacks *a)
{event("free-sem");printf("(%zu)",(size_t)s);}
static void custom_lock(AVHWFramesContext *c,AVVkFrame *f){}
static void custom_unlock(AVHWFramesContext *c,AVVkFrame *f){}

enum Mode {
    DEFAULT, SEPARATE, LINEAR, DRM, USER_POOL, SINGLE_QUEUE, NO_EXPORT, NVIDIA, MOLTEN, HOST, VIDEO_NO_PROFILE,
    VIDEO_DECODE_PROFILE, VIDEO_ENCODE_PROFILE, DECODE_DPB, DECODE_DST, ENCODE_DPB, EXPLICIT_GOOD, EXPLICIT_BAD,
    PIXEL_BAD, CAPS_BAD, MOD_NOT_FOUND, MEMORY_BAD, PREP_GENERAL, EXPLICIT_FLAGS, EMPTY_MODS, THREE_PLANES, FOUR_PLANES
};
static void configure_memory(VulkanDevicePriv *p)
{
    p->mprops.memoryTypeCount=4;
    p->mprops.memoryHeapCount=2;
    p->mprops.memoryHeaps[0].size=256; p->mprops.memoryHeaps[1].size=UINT64_C(0x200000000);
    p->mprops.memoryTypes[0]=(VkMemoryType){.propertyFlags=VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,.heapIndex=0};
    p->mprops.memoryTypes[1]=(VkMemoryType){.propertyFlags=VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT,.heapIndex=1};
    p->mprops.memoryTypes[2]=(VkMemoryType){.propertyFlags=VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,.heapIndex=1};
    p->mprops.memoryTypes[3]=(VkMemoryType){.propertyFlags=VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT|VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT,.heapIndex=1};
    p->props.properties.limits.minMemoryMapAlignment=256;
}
static void show_frame(AVFrame *fr)
{
    AVVkFrame *f=(AVVkFrame*)fr->data[0];
    printf(" frame(%d,%d,%d,%u,%u",fr->width,fr->height,fr->format,f->tiling,f->flags);
    for(int j=0;j<ff_vk_count_images(f);j++)
        printf(",%zu/%zu/%zu/%zu/%u/%u/%u/%"PRIu64,(size_t)f->img[j],(size_t)f->mem[j],(size_t)f->sem[j],
               f->size[j],f->queue_family[j],f->layout[j],f->access[j],f->sem_value[j]);
    printf(")");
}
static int exercise(enum Mode mode,const char *fail,int index,int expected)
{
    AVVulkanDeviceQueueFamily queue[2]={{.idx=2,.num=3},{.idx=11,.num=4}};
    VulkanDevicePriv vk={.compute_qf=&queue[0],.transfer_qf=&queue[1]};
    AVHWDeviceContext dev={.hwctx=&vk};
    VulkanFramesPriv fp={0}; active=&fp;
    FFHWFramesContext frames={.p={.device_ctx=&dev,.hwctx=&fp,.sw_format=AV_PIX_FMT_NV12,.width=63,.height=35}};
    AVHWFramesContext *fc=&frames.p;
    AVVulkanFramesContext *v=&fp.p;
    uint64_t mods[]={0x87,test_modifier};
    VkImageDrmFormatModifierListCreateInfoEXT ml={.sType=VK_STRUCTURE_TYPE_IMAGE_DRM_FORMAT_MODIFIER_LIST_CREATE_INFO_EXT,.drmFormatModifierCount=mode==EMPTY_MODS ? 0 : 2,.pDrmFormatModifiers=mods};
    VkVideoProfileInfoKHR profile={.sType=VK_STRUCTURE_TYPE_VIDEO_PROFILE_INFO_KHR,.videoCodecOperation=mode==VIDEO_ENCODE_PROFILE ? VK_VIDEO_CODEC_OPERATION_ENCODE_H264_BIT_KHR : VK_VIDEO_CODEC_OPERATION_DECODE_H264_BIT_KHR};
    VkVideoProfileListInfoKHR profiles={.sType=VK_STRUCTURE_TYPE_VIDEO_PROFILE_LIST_INFO_KHR,.profileCount=1,.pProfiles=&profile};
    VkBaseInStructure alloc_tail[4]={{.sType=VK_STRUCTURE_TYPE_MEMORY_PRIORITY_ALLOCATE_INFO_EXT},{.sType=VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO}};
    fault=fail; nth=index; reached=events=images=sems=allocations=0;
    refuse_formats=mode==CAPS_BAD; bad_modifier=mode==MOD_NOT_FOUND; unavailable_memory=mode==MEMORY_BAD;
    fixture_features=baseline;
    vk.vkctx.vkfn=(FFVulkanFunctions){.GetPhysicalDeviceFormatProperties2=properties,.GetImageDrmFormatModifierPropertiesEXT=get_modifier,
        .GetPhysicalDeviceImageFormatProperties2=query_export,.CreateImage=make_image,.CreateSemaphore=make_sem,
        .GetImageMemoryRequirements2=requirements,.AllocateMemory=allocate,.BindImageMemory2=bind,.WaitSemaphores=wait_sem,
        .FreeMemory=free_mem,.DestroyImage=free_image,.DestroySemaphore=free_sem};
    vk.nb_img_qfs=mode==SINGLE_QUEUE ? 1 : 2;vk.img_qfs[0]=2;vk.img_qfs[1]=11;
    configure_memory(&vk);
    if(mode!=NO_EXPORT){
        vk.ext_sem_props_opaque.externalSemaphoreFeatures=VK_EXTERNAL_SEMAPHORE_FEATURE_EXPORTABLE_BIT;
        vk.vkctx.extensions=FF_VK_EXT_EXTERNAL_WIN32_MEMORY|FF_VK_EXT_EXTERNAL_WIN32_SEM|
                            FF_VK_EXT_EXTERNAL_FD_MEMORY|FF_VK_EXT_EXTERNAL_FD_SEM|FF_VK_EXT_EXTERNAL_DMABUF_MEMORY;
    }
    if(mode==DRM || mode==MOD_NOT_FOUND || mode==EMPTY_MODS){
        vk.vkctx.extensions|=FF_VK_EXT_DRM_MODIFIER_FLAGS;v->tiling=VK_IMAGE_TILING_DRM_FORMAT_MODIFIER_EXT;
        v->create_pnext=&ml;
        fp.modifier_info=av_mallocz(sizeof(*fp.modifier_info));
        fp.modifier_info->pDrmFormatModifiers=av_memdup(mods,sizeof(mods));
    }
    if(mode==SEPARATE||mode==MEMORY_BAD||mode==THREE_PLANES)vk.disable_multiplane=1;
    if(mode==THREE_PLANES)fc->sw_format=AV_PIX_FMT_YUV420P;
    if(mode==FOUR_PLANES)fc->sw_format=AV_PIX_FMT_YUVA420P;
    if(mode==LINEAR){vk.use_linear_images=1;v->flags|=AV_VK_FRAME_FLAG_DISABLE_MULTIPLANE;}
    if(mode==USER_POOL){fc->pool=av_buffer_pool_init2(sizeof(AVVkFrame),fc,vulkan_pool_alloc,NULL);v->lock_frame=custom_lock;v->unlock_frame=custom_unlock;}
    if(mode==NVIDIA||mode==MOLTEN||mode==HOST){
        vk.vkctx.extensions|=FF_VK_EXT_HOST_IMAGE_COPY;fixture_features|=VK_FORMAT_FEATURE_2_HOST_IMAGE_TRANSFER_BIT_EXT;
        vk.dprops.driverID=mode==NVIDIA ? VK_DRIVER_ID_NVIDIA_PROPRIETARY : mode==MOLTEN ? VK_DRIVER_ID_MOLTENVK : VK_DRIVER_ID_MESA_LLVMPIPE;
    }
    if(mode==VIDEO_NO_PROFILE||mode==VIDEO_DECODE_PROFILE||mode==VIDEO_ENCODE_PROFILE){
        vk.vkctx.extensions|=FF_VK_EXT_VIDEO_ENCODE_QUEUE|FF_VK_EXT_VIDEO_MAINTENANCE_1;
        fixture_features|=VK_FORMAT_FEATURE_2_VIDEO_ENCODE_INPUT_BIT_KHR;
        if(mode!=VIDEO_NO_PROFILE)v->create_pnext=&profiles;
    }
    if(mode==DECODE_DPB)v->usage=VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR;
    if(mode==DECODE_DST)v->usage=VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR|VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR;
    if(mode==ENCODE_DPB)v->usage=VK_IMAGE_USAGE_VIDEO_ENCODE_DPB_BIT_KHR;
    if(mode==EXPLICIT_GOOD||mode==EXPLICIT_BAD){v->format[0]=VK_FORMAT_R8_UNORM;v->format[1]=mode==EXPLICIT_GOOD ? VK_FORMAT_R8G8_UNORM : VK_FORMAT_R16_UNORM;}
    if(mode==PIXEL_BAD)fc->sw_format=AV_PIX_FMT_NONE;
    if(mode==EXPLICIT_FLAGS){v->nb_layers=3;v->img_flags=VK_IMAGE_CREATE_CUBE_COMPATIBLE_BIT;}
    for(int i=0;i<2;i++)v->alloc_pnext[i]=&alloc_tail[i];
    fp.tmp=av_buffer_pool_init(32,NULL);
    printf("%03d mode=%d fault=%s/%d",++cases,mode,fail ? fail : "-",index);
    int ret=ff_hwcontext_type_vulkan.frames_init(fc);
    printf(" init(%d,%u,%u,%u,%d,%u,%u,%d,%d,%d,%u)",ret,v->tiling,v->usage,v->img_flags,v->nb_layers,v->format[0],v->format[1],
           !!frames.pool_internal,v->lock_frame==custom_lock,v->unlock_frame==custom_unlock,fp.drm_format_modifier_properties[0].drmFormatModifierPlaneCount);
    if(!ret){
        if(!fc->pool)fc->pool=frames.pool_internal;
        if(mode==PREP_GENERAL)v->usage=VK_IMAGE_USAGE_SAMPLED_BIT;
        for(int pass=0;pass<2;pass++){
            AVFrame fr={0};ret=ff_hwcontext_type_vulkan.frames_get_buffer(fc,&fr);
            printf(" get(%d)",ret);if(ret<0)break;
            show_frame(&fr);AVVkFrame *f=(AVVkFrame*)fr.data[0];
            v->lock_frame(fc,f);v->unlock_frame(fc,f);
            for(int j=0;j<ff_vk_count_images(f);j++)f->sem_value[j]=UINT64_C(0x100001254)+j;
            av_buffer_unref(&fr.buf[0]);
        }
    }
    if(mode==USER_POOL)av_buffer_pool_uninit(&fc->pool);
    av_buffer_pool_uninit(&frames.pool_internal);
    ff_hwcontext_type_vulkan.frames_uninit(fc);
    printf(" final(%d,%d,%d) events=%d\n",ret,!!fp.modifier_info,!!fp.tmp,events);
    int bad=ret!=expected || (fail && reached<index) || fp.modifier_info || fp.tmp;
    if(bad)fprintf(stderr,"case %d returned %d, expected %d, reached %d\n",cases,ret,expected,reached);
    return bad;
}
static int memory_cases(void)
{
    int errors=0;
    VulkanDevicePriv p={0};AVHWDeviceContext dev={.hwctx=&p};configure_memory(&p);
    p.vkctx.vkfn.AllocateMemory=allocate;
    for(unsigned bits=0;bits<16;bits++)for(unsigned flags=0;flags<4;flags++)for(unsigned big=0;big<3;big++){
        VkMemoryRequirements req={.size=big==0?255:big==1?UINT64_C(0x100000011):UINT64_C(0x300000011),.memoryTypeBits=bits};
        VkMemoryPropertyFlagBits out=VK_MEMORY_PROPERTY_LAZILY_ALLOCATED_BIT;
        VkDeviceMemory mem=HANDLE(VkDeviceMemory,999);int chosen=-1;
        for(int i=0;i<4;i++){VkMemoryType type=p.mprops.memoryTypes[i];if((bits&(1U<<i))&&(type.propertyFlags&flags)==flags&&req.size<=p.mprops.memoryHeaps[type.heapIndex].size){chosen=i;break;}}
        fault=NULL;allocations=events=0;
        printf("%03d memory(%u,%u,%u)",++cases,bits,flags,big);
        int result=alloc_mem(&dev,&req,flags,NULL,&out,&mem);
        printf(" result(%d,%u,%zu)\n",result,out,(size_t)mem);
        if(chosen<0 ? result!=AVERROR(EINVAL)||mem!=HANDLE(VkDeviceMemory,999) : result||out!=(VK_MEMORY_PROPERTY_LAZILY_ALLOCATED_BIT|p.mprops.memoryTypes[chosen].propertyFlags)) errors++;
    }
    return errors;
}
static void partial_frame(unsigned img_count,unsigned sem_count)
{
    VulkanDevicePriv p={0}; AVHWDeviceContext dev={.hwctx=&p}; AVHWFramesContext fc={.device_ctx=&dev};
    p.vkctx.vkfn=(FFVulkanFunctions){.WaitSemaphores=wait_sem,.DestroyImage=free_image,.DestroySemaphore=free_sem,.FreeMemory=free_mem};
    AVVkFrame *f=av_vk_frame_alloc();
    for(unsigned i=0;i<img_count;i++){f->img[i]=HANDLE(VkImage,10+i);f->mem[i]=HANDLE(VkDeviceMemory,30+i);}
    for(unsigned i=0;i<sem_count;i++){f->sem[i]=HANDLE(VkSemaphore,20+i);f->sem_value[i]=UINT64_C(0x100000023)+i;}
    fault=NULL;events=0;printf("%03d partial(%u,%u)",++cases,img_count,sem_count);
    vulkan_frame_free(&fc,f);printf(" events=%d\n",events);
}
static int suite(void)
{
    av_log_set_level(AV_LOG_QUIET);
    int errors=memory_cases();
    for(int m=DEFAULT;m<=FOUR_PLANES;m++){
        int expected=m==EXPLICIT_BAD||m==PIXEL_BAD ? AVERROR(EINVAL) : m==CAPS_BAD ? AVERROR(ENOTSUP) :
                     m==MOD_NOT_FOUND ? AVERROR_EXTERNAL : m==MEMORY_BAD ? AVERROR(ENOMEM) : 0;
        errors+=exercise(m,NULL,1,expected);
    }
    for(int n=1;n<=3;n++)errors+=exercise(DEFAULT,"exec-init",n,AVERROR(EIO));
    errors+=exercise(DEFAULT,"frame-alloc",1,AVERROR(ENOMEM));errors+=exercise(DEFAULT,"frame-alloc",2,AVERROR(ENOMEM));
    for(int n=1;n<=4;n++){
        errors+=exercise(SEPARATE,"image",n,n<=2?AVERROR(EINVAL):AVERROR(ENOMEM));
        errors+=exercise(SEPARATE,"semaphore",n,n<=2?AVERROR_EXTERNAL:AVERROR(ENOMEM));
    }
    errors+=exercise(DRM,"get-modifier",1,AVERROR_EXTERNAL);
    errors+=exercise(DRM,"calloc",1,AVERROR(ENOMEM));errors+=exercise(DRM,"calloc",2,AVERROR(ENOMEM));
    errors+=exercise(DEFAULT,"buffer-pool",1,AVERROR(ENOMEM));
    errors+=exercise(SEPARATE,"alloc-memory",1,AVERROR(ENOMEM));errors+=exercise(SEPARATE,"alloc-memory",2,AVERROR(ENOMEM));
    errors+=exercise(SEPARATE,"bind",1,AVERROR(ENOMEM));errors+=exercise(SEPARATE,"prepare",1,AVERROR(ENOMEM));
    errors+=exercise(DEFAULT,"buffer-wrap",1,AVERROR(ENOMEM));errors+=exercise(DEFAULT,"buffer-get",1,AVERROR(ENOMEM));
    errors+=exercise(DEFAULT,"export-query",1,0);errors+=exercise(DEFAULT,"wait",1,0);
    partial_frame(2,0); partial_frame(3,2); partial_frame(2,3);
    return errors;
}
int main(void)
{
    int errors=0;
#ifdef _WIN32
    for(win8=0;win8<=1;win8++) {
        printf("Windows handle class: %s\n",win8?"opaque WIN32":"opaque WIN32 KMT");
        errors+=suite();
    }
#else
    errors=suite();
#endif
    fprintf(stderr,"%d cases, %d outcome mismatches\n",cases,errors);
    return !!errors;
}
