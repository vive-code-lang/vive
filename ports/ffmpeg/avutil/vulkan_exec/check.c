/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stddef.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/internal.h"
#include "libavutil/mem.h"
#include "libavutil/vulkan.h"

enum op { OK, MAKE_POOL, MAKE_COMMAND, MAKE_QUERY, MAKE_FENCE, BEGIN, END, SUBMIT };
static struct {
    enum op op;
    int nth, calls, cp, cb, fence, query, sem, locked, queue_lock, unsubmitted_wait;
    int next, fence_state[256];
} g;
static FFVulkanContext s;
static AVVulkanDeviceContext device;
static AVVulkanDeviceQueueFamily qf={.idx=3,.num=2};
static const AVClass cl={.class_name="exec-fixture",.item_name=av_default_item_name,.version=LIBAVUTIL_VERSION_INT};
#define NUM(h) ((int)(uintptr_t)(h))
#define HANDLE(t,i) ((t)(uintptr_t)(i))
static void need(int ok) { if(!ok) abort(); }
static void fault(enum op op,int n) { g.op=op;g.nth=n;g.calls=0; }
static VkResult answer(enum op op) { return op==g.op && ++g.calls==g.nth ? VK_ERROR_DEVICE_LOST : VK_SUCCESS; }
static void row(const char *op,int x,int y,int z) { printf("%s %d %d %d\n",op,x,y,z); }
static VKAPI_ATTR VkResult VKAPI_CALL make_pool(VkDevice d,const VkCommandPoolCreateInfo *p,const VkAllocationCallbacks *a,VkCommandPool *out)
{
    row("command-pool",p->sType,p->queueFamilyIndex,p->flags);VkResult r=answer(MAKE_POOL);
    if(!r){*out=HANDLE(VkCommandPool,++g.next);g.cp++;}return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL make_command(VkDevice d,const VkCommandBufferAllocateInfo *p,VkCommandBuffer *out)
{
    row("command",NUM(p->commandPool),p->level,p->commandBufferCount);VkResult r=answer(MAKE_COMMAND);
    if(!r){*out=HANDLE(VkCommandBuffer,++g.next);g.cb++;}return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL make_query(VkDevice d,const VkQueryPoolCreateInfo *p,const VkAllocationCallbacks *a,VkQueryPool *out)
{
    row("query",p->queryType,p->queryCount,p->pNext!=NULL);VkResult r=answer(MAKE_QUERY);
    if(!r){*out=HANDLE(VkQueryPool,++g.next);g.query++;}return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL make_fence(VkDevice d,const VkFenceCreateInfo *p,const VkAllocationCallbacks *a,VkFence *out)
{
    row("fence",p->sType,p->flags,0);VkResult r=answer(MAKE_FENCE);
    if(!r){*out=HANDLE(VkFence,++g.next);g.fence_state[g.next]=1;g.fence++;}return r;
}
static VKAPI_ATTR void VKAPI_CALL get_queue(VkDevice d,uint32_t q,uint32_t i,VkQueue *out)
{ row("queue",q,i,0);*out=HANDLE(VkQueue,100+i); }
static VKAPI_ATTR void VKAPI_CALL free_commands(VkDevice d,VkCommandPool p,uint32_t n,const VkCommandBuffer *b)
{ row("free-command",NUM(p),n,NUM(*b));g.cb-=n; }
static VKAPI_ATTR void VKAPI_CALL free_pool(VkDevice d,VkCommandPool p,const VkAllocationCallbacks *a)
{ row("free-pool",NUM(p),0,0);g.cp--; }
static VKAPI_ATTR void VKAPI_CALL free_query(VkDevice d,VkQueryPool p,const VkAllocationCallbacks *a)
{ row("free-query",NUM(p),0,0);g.query--; }
static VKAPI_ATTR void VKAPI_CALL free_fence(VkDevice d,VkFence f,const VkAllocationCallbacks *a)
{ row("free-fence",NUM(f),0,0);g.fence--; }
static VKAPI_ATTR void VKAPI_CALL free_descriptor(VkDevice d,VkDescriptorPool p,const VkAllocationCallbacks *a)
{ row("free-descriptor",NUM(p),0,0); }
static VKAPI_ATTR void VKAPI_CALL free_sem(VkDevice d,VkSemaphore sem,const VkAllocationCallbacks *a)
{ row("free-sem",NUM(sem),0,0);g.sem++; }
static VKAPI_ATTR VkResult VKAPI_CALL wait_fences(VkDevice d,uint32_t n,const VkFence *f,VkBool32 all,uint64_t timeout)
{
    row("wait",NUM(*f),n,all && timeout==UINT64_MAX);
    if(!g.fence_state[NUM(*f)]){g.unsubmitted_wait++;return VK_TIMEOUT;}
    g.fence_state[NUM(*f)]=1;return VK_SUCCESS;
}
static VKAPI_ATTR VkResult VKAPI_CALL reset_fences(VkDevice d,uint32_t n,const VkFence *f)
{ row("reset",NUM(*f),n,0);g.fence_state[NUM(*f)]=0;return VK_SUCCESS; }
static VKAPI_ATTR VkResult VKAPI_CALL begin_cmd(VkCommandBuffer c,const VkCommandBufferBeginInfo *p)
{ row("begin",NUM(c),p->flags,p->sType);return answer(BEGIN); }
static VKAPI_ATTR VkResult VKAPI_CALL end_cmd(VkCommandBuffer c)
{ row("end",NUM(c),0,0);return answer(END); }
static VKAPI_ATTR void VKAPI_CALL reset_query(VkCommandBuffer c,VkQueryPool q,uint32_t start,uint32_t n)
{ row("reset-query",NUM(q),start,n); }
static VKAPI_ATTR VkResult VKAPI_CALL query_results(VkDevice d,VkQueryPool p,uint32_t first,uint32_t count,size_t z,void *out,VkDeviceSize stride,VkQueryResultFlags flags)
{ row("get-query",first,count,flags);need(stride==z && out);memset(out,0x41,z);return VK_NOT_READY; }
static VKAPI_ATTR VkResult VKAPI_CALL submit(VkQueue q,uint32_t count,const VkSubmitInfo2 *p,VkFence f)
{
    need(count==1 && p->commandBufferInfoCount==1 && p->sType==VK_STRUCTURE_TYPE_SUBMIT_INFO_2);
    row("submit",NUM(q),NUM(p->pCommandBufferInfos[0].commandBuffer),NUM(f));
    for(int k=0;k<2;k++){
        const VkSemaphoreSubmitInfo *items=k?p->pSignalSemaphoreInfos:p->pWaitSemaphoreInfos;
        unsigned n=k?p->signalSemaphoreInfoCount:p->waitSemaphoreInfoCount;
        for(unsigned i=0;i<n;i++)
            printf("sem %d %d %"PRIu64" %"PRIu64"\n",k,NUM(items[i].semaphore),items[i].value,(uint64_t)items[i].stageMask);
    }
    VkResult r=answer(SUBMIT);
    if(!r)g.fence_state[NUM(f)]=2;
    return r;
}
static void lock_frame(AVHWFramesContext *c,AVVkFrame *v) { row("frame-lock",++g.locked,0,0); }
static void unlock_frame(AVHWFramesContext *c,AVVkFrame *v) { row("frame-unlock",--g.locked,0,0); }
#if FF_API_VULKAN_SYNC_QUEUES
static void lock_queue(AVHWDeviceContext *d,uint32_t q,uint32_t i){ row("queue-lock",q,i,++g.queue_lock); }
static void unlock_queue(AVHWDeviceContext *d,uint32_t q,uint32_t i){ row("queue-unlock",q,i,--g.queue_lock); }
#endif
static void setup(void)
{
    av_log_set_level(AV_LOG_QUIET);s.class=&cl;s.hwctx=&device;
    s.vkfn.CreateCommandPool=make_pool;s.vkfn.AllocateCommandBuffers=make_command;s.vkfn.CreateQueryPool=make_query;s.vkfn.CreateFence=make_fence;
    s.vkfn.GetDeviceQueue=get_queue;s.vkfn.FreeCommandBuffers=free_commands;s.vkfn.DestroyCommandPool=free_pool;
    s.vkfn.DestroyFence=free_fence;s.vkfn.DestroyQueryPool=free_query;s.vkfn.DestroyDescriptorPool=free_descriptor;s.vkfn.DestroySemaphore=free_sem;
    s.vkfn.WaitForFences=wait_fences;s.vkfn.ResetFences=reset_fences;s.vkfn.BeginCommandBuffer=begin_cmd;s.vkfn.EndCommandBuffer=end_cmd;
    s.vkfn.QueueSubmit2=submit;s.vkfn.CmdResetQueryPool=reset_query;s.vkfn.GetQueryPoolResults=query_results;
#if FF_API_VULKAN_SYNC_QUEUES
FF_DISABLE_DEPRECATION_WARNINGS
    device.lock_queue=lock_queue;device.unlock_queue=unlock_queue;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
}

struct fixture {AVVulkanFramesContext hw;AVFrame *frame;};
static void picture(struct fixture *f)
{
    AVFrame *p=f->frame=av_frame_alloc();need(p!=NULL);
    p->format=AV_PIX_FMT_VULKAN;p->width=16;p->height=9;
    p->buf[0]=av_buffer_allocz(sizeof(AVVkFrame));p->hw_frames_ctx=av_buffer_allocz(sizeof(AVHWFramesContext));
    need(p->buf[0] && p->hw_frames_ctx);p->data[0]=p->buf[0]->data;
    ((AVHWFramesContext*)p->hw_frames_ctx->data)->hwctx=&f->hw;
    f->hw.lock_frame=lock_frame;f->hw.unlock_frame=unlock_frame;
    AVVkFrame *v=(AVVkFrame*)p->data[0];
    for(int i=0;i<2;i++){v->img[i]=HANDLE(VkImage,20+i);v->sem[i]=HANDLE(VkSemaphore,30+i);v->sem_value[i]=70+i;}
}
static void submit_case(FFVkExecContext *e,struct fixture *f,enum op fail)
{
    AVFrame *p=f->frame,*alias=av_frame_clone(p),*sw=av_frame_alloc();VkSemaphore sem;
    AVBufferRef *r=av_buffer_alloc(5), *adopt=av_buffer_ref(r); uint64_t mirror=0;
    AVBufferRef *refs[]={NULL,r};VkSemaphore signal=HANDLE(VkSemaphore,44),incoming[]={HANDLE(VkSemaphore,45),HANDLE(VkSemaphore,46)};
    uint32_t barriers=0;VkImageMemoryBarrier2 bar={.sType=VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2,
        .dstQueueFamilyIndex=9,.dstAccessMask=VK_ACCESS_2_MEMORY_READ_BIT,.newLayout=VK_IMAGE_LAYOUT_GENERAL};
    need(r && adopt && alias && sw);sw->format=AV_PIX_FMT_GRAY8;sw->width=4;sw->height=4;need(av_frame_get_buffer(sw,1)==0);
    fault(OK,0);need(ff_vk_exec_start(&s,e)==0);
    need(ff_vk_exec_add_dep_buf(&s,e,refs,2,1)==0 && ff_vk_exec_add_dep_buf(&s,e,&adopt,1,0)==0);
    need(ff_vk_exec_add_dep_sw_frame(&s,e,sw)==0);
    need(ff_vk_exec_add_dep_wait_sem(&s,e,HANDLE(VkSemaphore,47),64,VK_PIPELINE_STAGE_2_BLIT_BIT)==0);
    need(ff_vk_exec_add_dep_bool_sem(&s,e,&signal,1,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,0)==0);
    need(ff_vk_exec_add_dep_bool_sem(&s,e,incoming,2,VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,1)==0);
    need(ff_vk_exec_mirror_sem_value(&s,e,&sem,&mirror,p)==AVERROR(EINVAL));
    need(ff_vk_exec_add_dep_frame(&s,e,p,1,2)==0 && ff_vk_exec_add_dep_frame(&s,e,alias,7,9)==1);
    need(ff_vk_exec_mirror_sem_value(&s,e,&sem,&mirror,alias)==0);
    ff_vk_exec_update_frame(&s,e,p,&bar,&barriers);ff_vk_exec_update_frame(&s,e,alias,&bar,&barriers);
    AVVkFrame *v=(AVVkFrame*)p->data[0];uint64_t first=v->sem_value[0];
    fault(fail,1);int rc=ff_vk_exec_submit(&s,e);
    printf("done %d %d %d %"PRIu64" %d %d %d %d\n",fail,rc,barriers,mirror,NUM(sem),
           v->layout[0],av_buffer_get_ref_count(r),av_buffer_get_ref_count(sw->buf[0]));
    need(barriers==1 && !g.locked && !g.queue_lock);
    need(mirror==first+(rc==0) && v->sem_value[0]==mirror);
    if(!rc)ff_vk_exec_wait(&s,e);
    need(av_buffer_get_ref_count(r)==1 && av_buffer_get_ref_count(sw->buf[0])==1);
    av_buffer_unref(&r);av_frame_free(&sw);av_frame_free(&alias);fault(OK,0);
}
static void imported_failure(FFVkExecContext *e,struct fixture *f)
{
    VkSemaphore imported[]={HANDLE(VkSemaphore,80),HANDLE(VkSemaphore,81)};int before=g.sem;
    need(ff_vk_exec_add_dep_bool_sem(&s,e,imported,2,7,1)==0);
    av_max_alloc(1);int rc=ff_vk_exec_add_dep_frame(&s,e,f->frame,0,7);av_max_alloc(INT_MAX);
    row("import-rollback",rc,g.sem-before,e->nb_buf_deps);need(rc==AVERROR(ENOMEM) && g.sem==before+2 && !g.locked);
    av_max_alloc(1);rc=ff_vk_exec_add_dep_bool_sem(&s,e,imported,2,7,1);av_max_alloc(INT_MAX);
    row("temp-allocation",rc,g.sem-before,e->sem_wait_cnt);need(rc==AVERROR(ENOMEM) && g.sem==before+4);
    AVFrame borrowed=*f->frame;borrowed.buf[0]=NULL;
    need(ff_vk_exec_add_dep_frame(&s,e,&borrowed,0,7)==0 && !e->nb_buf_deps);
    ff_vk_exec_discard_deps(&s,e);need(!g.locked);
}
struct distribution {FFVkExecPool *pool;int hist[3];};
static void *pick(void *arg)
{
    struct distribution *d=arg;
    for(int i=0;i<300;i++)d->hist[ff_vk_exec_get(&s,d->pool)->idx]++;
    return NULL;
}
static void ordinary(void)
{
    FFVkExecPool p={0};struct fixture f={0};picture(&f);
    VkQueryPoolVideoEncodeFeedbackCreateInfoKHR feedback={.sType=VK_STRUCTURE_TYPE_QUERY_POOL_VIDEO_ENCODE_FEEDBACK_CREATE_INFO_KHR,
        .encodeFeedbackFlags=9};
    need(ff_vk_exec_pool_init(&s,&qf,&p,3,2,VK_QUERY_TYPE_VIDEO_ENCODE_FEEDBACK_KHR,1,NULL)==AVERROR(EINVAL));
    need(ff_vk_exec_pool_init(&s,&qf,&p,3,2,VK_QUERY_TYPE_VIDEO_ENCODE_FEEDBACK_KHR,1,&feedback)==0);
    for(int i=0;i<3;i++)row("context",p.contexts[i].idx,p.contexts[i].qi,p.contexts[i].query_idx);
    struct distribution ds[2]={{.pool=&p},{.pool=&p}}; pthread_t th[2];
    for(int i=0;i<2;i++)need(pthread_create(&th[i],NULL,pick,&ds[i])==0);
    for(int i=0;i<2;i++)need(pthread_join(th[i],NULL)==0);
    for(int i=0;i<3;i++)need(ds[0].hist[i]+ds[1].hist[i]==200);
    FFVkExecContext *e=ff_vk_exec_get(&s,&p);need(e->idx==0);
    void *data=NULL;p.query_64bit=1;
    need(ff_vk_exec_get_query(&s,e,&data,VK_QUERY_RESULT_WAIT_BIT)==VK_NOT_READY && data==e->query_data);
    p.query_64bit=0;p.query_statuses=0;
    need(ff_vk_exec_get_query(&s,e,NULL,VK_QUERY_RESULT_64_BIT|VK_QUERY_RESULT_WITH_STATUS_BIT_KHR)==VK_NOT_READY);
    FFVkExecContext zero={0};need(ff_vk_exec_get_query(&s,&zero,&data,0)==VK_INCOMPLETE);
    imported_failure(&p.contexts[2],&f);
    submit_case(e,&f,OK);submit_case(&p.contexts[1],&f,END);submit_case(&p.contexts[2],&f,SUBMIT);
    p.nb_reg_shd=1;p.reg_shd[0].desc_pool=HANDLE(VkDescriptorPool,90);p.reg_shd[0].desc_sets=av_calloc(2,sizeof(VkDescriptorSet));
    ff_vk_exec_pool_free(&s,&p);av_frame_free(&f.frame);
    need(!g.cp && !g.cb && !g.query && !g.fence && !g.locked && !g.queue_lock);
}
static int cleanup_failures(void)
{
    const enum op cases[]={MAKE_POOL,MAKE_COMMAND,MAKE_QUERY,MAKE_FENCE};
    for(unsigned i=0;i<sizeof(cases)/sizeof(*cases);i++){
        FFVkExecPool p={0};fault(cases[i],i==2?1:2);
        int rc=ff_vk_exec_pool_init(&s,&qf,&p,3,1,VK_QUERY_TYPE_TIMESTAMP,0,NULL);
        need(rc==AVERROR_EXTERNAL);if(p.pool_size)ff_vk_exec_pool_free(&s,&p);
        printf("rollback %u %d %d %d %d\n",i,g.cp,g.cb,g.query,g.fence);
        if(g.cp || g.cb || g.query || g.fence)return 1;
        ff_vk_exec_pool_free(&s,&p);
    }
    return 0;
}
static int abandoned(void)
{
    FFVkExecPool p={0};need(ff_vk_exec_pool_init(&s,&qf,&p,1,0,VK_QUERY_TYPE_TIMESTAMP,0,NULL)==0);
    FFVkExecContext *e=ff_vk_exec_get(&s,&p);need(ff_vk_exec_start(&s,e)==0 && ff_vk_exec_submit(&s,e)==0);
    fault(BEGIN,1);need(ff_vk_exec_start(&s,e)==AVERROR_EXTERNAL);
    ff_vk_exec_wait(&s,e);
    fault(OK,0);need(ff_vk_exec_start(&s,e)==0);
    fault(SUBMIT,1);need(ff_vk_exec_submit(&s,e)==AVERROR_EXTERNAL);
    ff_vk_exec_pool_free(&s,&p);printf("unsignalled-fence-waits %d\n",g.unsubmitted_wait);return g.unsubmitted_wait!=0;
}
int main(int argc,char **argv)
{
    setup();
    if(argc==2 && !strcmp(argv[1],"--rollback"))return cleanup_failures();
    if(argc==2 && !strcmp(argv[1],"--abandoned"))return abandoned();
    ordinary();return ferror(stdout);
}
