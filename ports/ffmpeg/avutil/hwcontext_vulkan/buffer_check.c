/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdlib.h>
#include "config.h"
#include "libavutil/vulkan.h"
#include "libavutil/mem.h"

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); abort(); } } while (0)
static void number(uint64_t n) { REQUIRE(fwrite(&n,sizeof(n),1,stdout)==1); }
static int fault, serial, imports, alive;
static FFVkExecContext recorder;
static AVFrame *software, *hardware;

static void release_buffer(void *opaque,uint8_t *ptr)
{
    FFVkBuffer *v=(void *)ptr; number(30); number((uintptr_t)v->buf);
    av_free(v->mapped_mem); av_free(v); alive--;
}
static int allocate(AVBufferRef **out,size_t size)
{
    FFVkBuffer *v=av_mallocz(sizeof(*v)); REQUIRE(v);
    v->buf=(VkBuffer)(uintptr_t)++serial; v->size=size; v->virtual_offset=16*serial;
    v->mapped_mem=av_mallocz(size); REQUIRE(v->mapped_mem);
    memset(v->mapped_mem,49+serial,size);
    *out=av_buffer_create((uint8_t *)v,sizeof(*v),release_buffer,NULL,0); REQUIRE(*out); alive++;
    return 0;
}
static int pooled(FFVulkanContext *s,AVBufferPool **pool,AVBufferRef **out,VkBufferUsageFlags usage,
                  void *next,size_t size,VkMemoryPropertyFlagBits props)
{
    number(1); number(usage); number(size); number(props);
    return fault==3 ? AVERROR(ENOMEM) : allocate(out,size);
}
static int host_map(FFVulkanContext *s,AVBufferRef **out,uint8_t *data,const AVBufferRef *src,VkBufferUsageFlags usage)
{
    number(2); number(usage); number(src->size); imports++;
    return fault==imports ? AVERROR(EINVAL) : allocate(out,src->size);
}
static int flush(FFVulkanContext *s,FFVkBuffer *v,VkDeviceSize offset,VkDeviceSize size,int upload)
{
    number(3); number(upload); number(offset); number(size);
    if (upload) REQUIRE(fwrite(v->mapped_mem,1,v->size,stdout)==v->size);
    return (fault==4 && upload) || (fault==9 && !upload) ? AVERROR(EIO) : 0;
}
static FFVkExecContext *acquire(FFVulkanContext *s,FFVkExecPool *pool) { number(4); return &recorder; }
static int begin(FFVulkanContext *s,FFVkExecContext *e) { REQUIRE(e==&recorder); number(5); return 0; }
static int dep(FFVulkanContext *s,FFVkExecContext *e,AVFrame *f,VkPipelineStageFlagBits2 a,VkPipelineStageFlagBits2 b)
{ REQUIRE(f==hardware); number(6); number(a); number(b); return fault==5 ? AVERROR(EIO) : 0; }
static int dep_sw(FFVulkanContext *s,FFVkExecContext *e,AVFrame *f)
{ REQUIRE(f==software); number(7); return fault==6 ? AVERROR(ENOMEM) : 0; }
static int dep_buffers(FFVulkanContext *s,FFVkExecContext *e,AVBufferRef **list,int n,int ref)
{
    number(8); number(n); number(ref);
    for (int i=0;i<n;i++) number((uintptr_t)((FFVkBuffer *)list[i]->data)->buf);
    return fault==7 ? AVERROR(ENOMEM) : 0;
}
static void barrier(FFVulkanContext *s,FFVkExecContext *e,AVFrame *f,VkImageMemoryBarrier2 *bar,int *n,
                    VkPipelineStageFlags2 a,VkPipelineStageFlags2 b,VkAccessFlagBits2 access,VkImageLayout layout,uint32_t family)
{
    AVVkFrame *frame=(void *)f->data[0]; REQUIRE(!*n && f==hardware);
    *n=ff_vk_count_images(frame); number(9); number(a); number(b); number(access); number(layout); number(family);
    for (int i=0;i<*n;i++) bar[i]=(VkImageMemoryBarrier2){
        .sType=VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2,.newLayout=layout,.image=frame->img[i] };
}
static VKAPI_ATTR void VKAPI_CALL record(VkCommandBuffer cmd,const VkDependencyInfo *info)
{ REQUIRE(cmd==recorder.buf); number(10); number(info->imageMemoryBarrierCount); }
static void region(VkCommandBuffer cmd,VkBuffer buffer,VkImage image,VkImageLayout layout,uint32_t ct,const VkBufferImageCopy *r)
{
    REQUIRE(cmd==recorder.buf && ct==1); number((uintptr_t)buffer); number((uintptr_t)image); number(layout);
    number(r->bufferOffset); number(r->bufferRowLength); number(r->bufferImageHeight);
    number(r->imageSubresource.layerCount); number(r->imageSubresource.aspectMask);
    number(r->imageExtent.width); number(r->imageExtent.height); number(r->imageExtent.depth);
}
static VKAPI_ATTR void VKAPI_CALL up(VkCommandBuffer c,VkBuffer b,VkImage i,VkImageLayout l,uint32_t n,const VkBufferImageCopy *r)
{ number(11); region(c,b,i,l,n,r); }
static VKAPI_ATTR void VKAPI_CALL down(VkCommandBuffer c,VkImage i,VkImageLayout l,VkBuffer b,uint32_t n,const VkBufferImageCopy *r)
{ number(12); region(c,b,i,l,n,r); }
static int submit(FFVulkanContext *s,FFVkExecContext *e) { number(13); return fault==8 ? AVERROR(EIO) : 0; }
static void wait_for(FFVulkanContext *s,FFVkExecContext *e) { number(14); }
static void discard(FFVulkanContext *s,FFVkExecContext *e) { number(15); }
#define ff_vk_get_pooled_buffer pooled
#define ff_vk_host_map_buffer host_map
#define ff_vk_flush_buffer flush
#define ff_vk_exec_get acquire
#define ff_vk_exec_start begin
#define ff_vk_exec_add_dep_frame dep
#define ff_vk_exec_add_dep_sw_frame dep_sw
#define ff_vk_exec_add_dep_buf dep_buffers
#define ff_vk_frame_barrier barrier
#define ff_vk_exec_submit submit
#define ff_vk_exec_wait wait_for
#define ff_vk_exec_discard_deps discard
#ifndef VIVE_VK_BACKEND_SOURCE
#define VIVE_VK_BACKEND_SOURCE "libavutil/hwcontext_vulkan.c"
#endif
#include VIVE_VK_BACKEND_SOURCE

int main(void)
{
    const enum AVPixelFormat formats[]={AV_PIX_FMT_NV12,AV_PIX_FMT_YUV420P,AV_PIX_FMT_RGBA};
    VulkanDevicePriv d={0}; VulkanFramesPriv p={0}; AVHWDeviceContext device={.hwctx=&d};
    AVHWFramesContext fc={.device_ctx=&device,.hwctx=&p,.width=13,.height=9};
    AVBufferRef owner={.data=(uint8_t *)&fc};
    d.props.properties.limits.optimalBufferCopyOffsetAlignment=32;
    d.props.properties.limits.optimalBufferCopyRowPitchAlignment=16;
    d.img_qfs[0]=7; d.vkctx.vkfn.CmdPipelineBarrier2=record; d.vkctx.vkfn.CmdCopyBufferToImage=up; d.vkctx.vkfn.CmdCopyImageToBuffer=down;
    recorder.buf=(VkCommandBuffer)(uintptr_t)8;
    av_log_set_level(AV_LOG_QUIET);
    unsigned cases=0;
    for (unsigned pixel=0;pixel<FF_ARRAY_ELEMS(formats);pixel++) for (int layout=0;layout<4;layout++)
       for (int mode=0;mode<4;mode++) for (int upload=0;upload<2;upload++) for (fault=0;fault<10;fault++) {
        AVVkFrame img={0}; AVFrame hw={ .hw_frames_ctx=&owner,.data[0]=(uint8_t *)&img };
        AVFrame *sw=av_frame_alloc(); REQUIRE(sw);
        hardware=&hw; software=sw; serial=imports=0;
        fc.sw_format=sw->format=formats[pixel]; sw->width=13; sw->height=9;
        int planes=av_pix_fmt_count_planes(sw->format);
        int nb=layout==0 ? 1 : layout==1 ? planes : layout==2 ? 2 : 3;
        for (int i=0;i<nb;i++) { sw->buf[i]=av_buffer_alloc(2048); REQUIRE(sw->buf[i]); memset(sw->buf[i]->data,71+i,2048); }
        for (int i=0;i<planes;i++) {
            sw->data[i]=sw->buf[FFMIN(i,nb-1)]->data+((i>=nb)?i*128:0);
            sw->linesize[i]=pixel==2 ? 64 : 24+i*4;
        }
        for (int i=0;i<(mode&1 ? planes : 1);i++) img.img[i]=(VkImage)(uintptr_t)(80+i);
        d.nb_img_qfs=1+(mode&1); d.vkctx.extensions=(mode&2) ? FF_VK_EXT_EXTERNAL_HOST_MEMORY : 0;
        int ret=vulkan_transfer_frame(&fc,sw,&hw,upload); number((uint32_t)ret);
        for (int i=0;i<planes;i++) REQUIRE(fwrite(sw->data[i],1,24,stdout)==24);
        REQUIRE(!alive); av_frame_free(&sw); cases++;
    }
    fprintf(stderr,"%u staged/imported transfer schedules\n",cases);
    return 0;
}
