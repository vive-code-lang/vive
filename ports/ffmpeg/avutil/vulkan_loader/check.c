/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/common.h"
#include "libavutil/vulkan_loader.h"

#define SLOT(inst, dev, ext, member) { "vk" #member, offsetof(FFVulkanFunctions, member), ext, inst, dev },
static const struct Slot {
    const char *name;
    size_t offset;
    uint64_t flag;
    int instance, device;
} slots[] = {
    FN_LIST(SLOT)
#ifdef _WIN32
    FN_LIST_WIN32(SLOT)
#endif
};
#undef SLOT

static const char *const extensions[] = {
    "VK_EXT_debug_utils", "VK_EXT_external_memory_dma_buf", "VK_EXT_image_drm_format_modifier",
    "VK_KHR_external_memory_fd", "VK_KHR_external_semaphore_fd", "VK_EXT_external_memory_host",
    "VK_EXT_physical_device_drm", "VK_EXT_shader_atomic_float", "VK_KHR_cooperative_matrix",
    "VK_NV_optical_flow", "VK_EXT_shader_object", "VK_KHR_shader_subgroup_rotate", "VK_EXT_host_image_copy",
    "VK_KHR_workgroup_memory_explicit_layout", "VK_EXT_shader_long_vector", "VK_EXT_shader_replicated_composites",
    "VK_EXT_zero_initialize_device_memory", "VK_KHR_shader_relaxed_extended_instruction",
    "VK_KHR_video_maintenance1", "VK_KHR_video_maintenance2", "VK_KHR_external_memory_win32",
    "VK_KHR_external_semaphore_win32", "VK_KHR_video_queue", "VK_KHR_video_encode_queue",
    "VK_KHR_video_decode_queue", "VK_KHR_video_encode_h264", "VK_KHR_video_decode_h264",
    "VK_KHR_video_encode_h265", "VK_KHR_video_decode_h265", "VK_KHR_video_decode_vp9",
    "VK_KHR_video_decode_av1", "VK_KHR_video_encode_av1", "VK_KHR_push_descriptor", "VK_KHR_shader_expect_assume",
    "VK_EXT_debug_utils", "", "VK_EXT_Debug_utils", "VK_EXT_debug_utils_other", "VK_KHR_video_decode_av",
};

static const VkInstance instance = (VkInstance)(uintptr_t)0x45;
static const VkDevice device = (VkDevice)(uintptr_t)0x72;
static volatile int called;
static void need(int ok) { if (!ok) abort(); }
static VKAPI_ATTR void VKAPI_CALL old(void) { called=1; }
static VKAPI_ATTR void VKAPI_CALL exact(void) { called=2; }
static VKAPI_ATTR void VKAPI_CALL ext(void) { called=3; }
static VKAPI_ATTR void VKAPI_CALL khr(void) { called=4; }
static PFN_vkVoidFunction const addresses[] = {exact, ext, khr, NULL};
static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL device_lookup(VkDevice d,const char *name);

static int dropped, mixed, trace, requests, messages;
static char message[256];

static void log_error(void *owner,int level,const char *format,va_list args)
{
    if (level==AV_LOG_ERROR) {
        vsnprintf(message,sizeof(message),format,args);
        messages++;
    }
}

static int slot_for(const char *name,size_t length)
{
    for (unsigned i=0;i<FF_ARRAY_ELEMS(slots);i++)
        if (strlen(slots[i].name)==length && !memcmp(slots[i].name,name,length)) return i;
    return -1;
}

static int supported_alias(int i)
{
    if (i==dropped) return 3;
    if (!mixed) return 0;
    if (slots[i].offset==offsetof(FFVulkanFunctions,GetDeviceProcAddr)) return 2;
    return i%4;
}

static PFN_vkVoidFunction response(char stage,const char *name)
{
    size_t n=strlen(name);
    int alias=0, i=slot_for(name,n);
    if (i<0 && n>=3) {
        if (!strcmp(name+n-3,"EXT")) alias=1;
        else if (!strcmp(name+n-3,"KHR")) alias=2;
        else abort();
        i=slot_for(name,n-3);
    }
    need(i>=0 && stage==(slots[i].device?'D':slots[i].instance?'I':'G'));
    if (trace || i==dropped) printf("lookup %c %s\n",stage,name);
    requests++;
    if (supported_alias(i)!=alias) return NULL;
    if (slots[i].offset==offsetof(FFVulkanFunctions,GetDeviceProcAddr))
        return (PFN_vkVoidFunction)device_lookup;
    return addresses[alias];
}

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL instance_lookup(VkInstance vk,const char *name)
{
    need(!vk || vk==instance);
    return response(vk?'I':'G',name);
}

static VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL device_lookup(VkDevice d,const char *name)
{
    need(d==device);
    return response('D',name);
}

static void exercise(int inst,int dev,uint64_t mask,int ragged,int missing,int verbose)
{
    AVVulkanDeviceContext hw={.inst=instance,.act_dev=device,.get_proc_addr=instance_lookup};
    AVHWDeviceContext ctx={.hwctx=&hw};
    FFVulkanFunctions f;
    const int total=FF_ARRAY_ELEMS(slots);
    mixed=ragged; dropped=missing; trace=verbose; requests=messages=0;message[0]=0;
    for (int i=0;i<total;i++) {
        PFN_vkVoidFunction previous=old;
        memcpy((uint8_t*)&f+slots[i].offset,&previous,sizeof(previous));
    }
    f.GetDeviceProcAddr=device_lookup;
    printf("load %d%d %016"PRIx64" %d %d\n",inst,dev,mask,ragged,missing);
    int rc=ff_vk_load_functions(&ctx,&f,mask,inst,dev), first_error=-1;
    for (int i=0;i<total;i++) {
        const struct Slot *s=&slots[i];
        int can_visit=(!s->instance || inst) && (!s->device || dev);
        if (can_visit && supported_alias(i)==3 && (s->flag & mask & ~FF_VK_EXT_NO_FLAG)) {
            first_error=i; break;
        }
    }
    need(rc==(first_error<0?0:AVERROR_EXTERNAL) && messages==(first_error>=0));
    if (first_error>=0) {
        need(strstr(message,slots[first_error].name)!=NULL);
        printf("error %s",message);
    }
    printf("result %d %d ",rc,requests);
    for (int i=0;i<total;i++) {
        const struct Slot *s=&slots[i];
        int is_proc=s->offset==offsetof(FFVulkanFunctions,GetDeviceProcAddr);
        PFN_vkVoidFunction got, expected=is_proc?(PFN_vkVoidFunction)device_lookup:old;
        if ((!s->instance || inst) && (!s->device || dev) && (first_error<0 || i<first_error)) {
            int a=supported_alias(i);
            expected=is_proc && a<3?(PFN_vkVoidFunction)device_lookup:addresses[a];
        }
        memcpy(&got,(uint8_t*)&f+s->offset,sizeof(got));
        need(got==expected);
        putchar(got==old?'P':got==exact?'E':got==ext?'X':got==khr?'K':got?'D':'.');
    }
    puts("");
}

int main(void)
{
    av_log_set_callback(log_error);
    const int n=FF_ARRAY_ELEMS(extensions), total=FF_ARRAY_ELEMS(slots);
    uint64_t union_mask=0;
    need(!ff_vk_extensions_to_mask(NULL,0) && !ff_vk_extensions_to_mask(NULL,-1));
    for (int i=0;i<n;i++) {
        uint64_t flag=ff_vk_extensions_to_mask(&extensions[i],1);
        printf("extension %s %016"PRIx64"\n",extensions[i],flag); union_mask|=flag;
    }
    need(ff_vk_extensions_to_mask(extensions,n)==union_mask);
    need((union_mask&(FF_VK_EXT_DEBUG_UTILS|FF_VK_EXT_VIDEO_ENCODE_H265))==(FF_VK_EXT_DEBUG_UTILS|FF_VK_EXT_VIDEO_ENCODE_H265));
    need(!ff_vk_extensions_to_mask(extensions+n-4,4));
    printf("catalog %d %016"PRIx64"\n",total,union_mask);
    for (int stage=0;stage<4;stage++) {
        exercise(stage>>1,stage&1,UINT64_MAX,0,-1,0);
        exercise(stage>>1,stage&1,0,1,-1,1);
    }
    for (int i=0;i<total;i++)
        if (slots[i].flag!=FF_VK_EXT_NO_FLAG) {
            exercise(1,1,slots[i].flag,0,i,0);
            exercise(1,1,~slots[i].flag,0,i,0);
        }
    exercise(1,1,UINT64_MAX,0,0,0);
    return ferror(stdout);
}
