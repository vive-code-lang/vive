/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vkexec.h"

#define VE_PTR(t, w) ((t *)(uintptr_t)(w))
#define VE_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define VC(w) VE_PTR(FFVulkanContext, w)
#define VP(w) VE_PTR(FFVkExecPool, w)
#define VE(w) VE_PTR(FFVkExecContext, w)
#define VF(w) VE_PTR(AVFrame, w)
#define VI(w) VE_PTR(AVVkFrame, w)
#if VK_USE_64_BIT_PTR_DEFINES
#define VE_SEM(w) ((VkSemaphore)(uintptr_t)(w))
#define VE_SEM_WORD(s) ((uint64_t)(uintptr_t)(s))
#else
#define VE_SEM(w) ((VkSemaphore)(w))
#define VE_SEM_WORD(s) ((uint64_t)(s))
#endif

typedef struct ViveExecSemaphores {
    int count;
    VkSemaphore sem[];
} ViveExecSemaphores;

typedef struct ViveExecSubmit {
    VkCommandBufferSubmitInfo command;
    VkSubmitInfo2 info;
} ViveExecSubmit;

static void destroy_tmp_semaphores(void *s, uint8_t *data)
{
    av_assert0(vive_vkexec_destroy_temp(VE_ADDR(s), VE_ADDR(data)));
}

bool ff_vive_vkp_reset_ticket(uint64_t pool)
{
    atomic_init(&VP(pool)->idx, 0);
    return true;
}

bool ff_vive_vkp_ticket(uint64_t pool, uint64_t *old, uint64_t *count)
{
    *old = atomic_fetch_add(&VP(pool)->idx, 1);
    *count = VP(pool)->pool_size;
    return true;
}

bool ff_vive_vkp_feedback(uint64_t chain, uint64_t *found, uint64_t *flags)
{
    const VkQueryPoolVideoEncodeFeedbackCreateInfoKHR *f = ff_vk_find_struct(VE_PTR(const void, chain),
        VK_STRUCTURE_TYPE_QUERY_POOL_VIDEO_ENCODE_FEEDBACK_CREATE_INFO_KHR);
    *found = f != NULL;
    *flags = f ? f->encodeFeedbackFlags : 0;
    return true;
}

bool ff_vive_vkp_pool_array(uint64_t pool, uint64_t count)
{
    FFVkExecPool *p = VP(pool);
    p->cmd_buf_pools = av_malloc((size_t)count * sizeof(*p->cmd_buf_pools));
    return p->cmd_buf_pools != NULL;
}

bool ff_vive_vkp_cmd_array(uint64_t pool, uint64_t count)
{
    FFVkExecPool *p = VP(pool);
    p->cmd_bufs = av_malloc((size_t)count * sizeof(*p->cmd_bufs));
    return p->cmd_bufs != NULL;
}

bool ff_vive_vkp_command_pool(uint64_t ctx, uint64_t pool, uint64_t i, uint64_t family, uint64_t *code)
{
    FFVulkanContext *s = VC(ctx);
    VkCommandPoolCreateInfo ci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_TRANSIENT_BIT | VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
        .queueFamilyIndex = family };
    *code = (int64_t)s->vkfn.CreateCommandPool(s->hwctx->act_dev, &ci, s->hwctx->alloc, &VP(pool)->cmd_buf_pools[i]);
    return true;
}

bool ff_vive_vkp_command_buffer(uint64_t ctx, uint64_t pool, uint64_t i, uint64_t *code)
{
    FFVulkanContext *s = VC(ctx);
    FFVkExecPool *p = VP(pool);
    VkCommandBufferAllocateInfo ci = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandPool = p->cmd_buf_pools[i], .commandBufferCount = 1 };
    *code = (int64_t)s->vkfn.AllocateCommandBuffers(s->hwctx->act_dev, &ci, &p->cmd_bufs[i]);
    return true;
}

bool ff_vive_vkp_query_pool(uint64_t ctx, uint64_t pool, uint64_t count, uint64_t kind, uint64_t chain, uint64_t *code)
{
    FFVulkanContext *s = VC(ctx);
    VkQueryPoolCreateInfo ci = { .sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .pNext = VE_PTR(const void, chain),
        .queryType = kind, .queryCount = count };
    *code = (int64_t)s->vkfn.CreateQueryPool(s->hwctx->act_dev, &ci, s->hwctx->alloc, &VP(pool)->query_pool);
    return true;
}

bool ff_vive_vkp_query_layout(uint64_t pool, uint64_t queries, uint64_t results, uint64_t stride, uint64_t size)
{
    FFVkExecPool *p = VP(pool);
    p->nb_queries = queries; p->query_results = results; p->query_statuses = queries;
    p->query_status_stride = stride; p->qd_size = size;
    return true;
}

bool ff_vive_vkp_query_storage(uint64_t pool, uint64_t count, uint64_t size)
{
    VP(pool)->query_data = av_calloc(count, size);
    return VP(pool)->query_data != NULL;
}

bool ff_vive_vkp_context_storage(uint64_t pool, uint64_t count)
{
    VP(pool)->contexts = av_calloc(count, sizeof(FFVkExecContext));
    return VP(pool)->contexts != NULL;
}

bool ff_vive_vkp_publish_count(uint64_t pool, uint64_t count)
{
    VP(pool)->pool_size = count;
    return true;
}

bool ff_vive_vkp_context_at(uint64_t pool, uint64_t i, uint64_t *execution)
{
    *execution = VE_ADDR(&VP(pool)->contexts[i]);
    return true;
}

bool ff_vive_vkp_fence(uint64_t ctx, uint64_t execution, uint64_t *code)
{
    FFVulkanContext *s = VC(ctx);
    VkFenceCreateInfo ci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, .flags = VK_FENCE_CREATE_SIGNALED_BIT };
    *code = (int64_t)s->vkfn.CreateFence(s->hwctx->act_dev, &ci, s->hwctx->alloc, &VE(execution)->fence);
    return true;
}

bool ff_vive_vkp_prepare(uint64_t ctx, uint64_t pool, uint64_t execution, uint64_t i, uint64_t query_i, uint64_t family, uint64_t queue)
{
    FFVulkanContext *s = VC(ctx);
    FFVkExecContext *e = VE(execution);
    FFVkExecPool *p = VP(pool);
    e->idx = i; e->parent = p;
    e->query_data = p->query_data ? (uint8_t *)p->query_data + p->qd_size * i : NULL;
    e->query_idx = query_i; e->buf = p->cmd_bufs[i];
    e->qi = queue; e->qf = family;
    s->vkfn.GetDeviceQueue(s->hwctx->act_dev, e->qf, e->qi, &e->queue);
    return true;
}

bool ff_vive_vkp_diagnostic(uint64_t ctx, uint64_t phase, uint64_t code)
{
    static const char *const cases[] = { "Command pool creation failure: %s\n", "Command buffer alloc failure: %s\n",
                                         "Query pool alloc failure: %s\n", "Failed to create submission fence: %s\n" };
    av_log(VC(ctx), AV_LOG_ERROR, cases[phase], ff_vk_ret2str((VkResult)code));
    return true;
}

bool ff_vive_vkp_pool_size(uint64_t pool, uint64_t *n)
{
    *n = VP(pool)->pool_size;
    return true;
}

bool ff_vive_vkp_fence_state(uint64_t execution, uint64_t *exists, uint64_t *submitted)
{
    *exists = VE(execution)->fence != VK_NULL_HANDLE;
    *submitted = VE(execution)->had_submission;
    return true;
}

bool ff_vive_vkp_free_fence(uint64_t ctx, uint64_t execution)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.DestroyFence(s->hwctx->act_dev, VE(execution)->fence, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkp_discard(uint64_t ctx, uint64_t execution)
{
    ff_vk_exec_discard_deps(VC(ctx), VE(execution));
    return true;
}

bool ff_vive_vkp_free_vectors(uint64_t execution)
{
    FFVkExecContext *e = VE(execution);
    av_free(e->frame_deps);
    av_free(e->sw_frame_deps);
    av_free(e->buf_deps);
    av_free(e->queue_family_dst);
    av_free(e->layout_dst);
    av_free(e->access_dst);
    av_free(e->frame_update);
    av_free(e->frame_locked);
    av_free(e->sem_sig);
    av_free(e->sem_sig_val_dst);
    av_free(e->sem_wait);
    return true;
}

bool ff_vive_vkp_shaders(uint64_t pool, uint64_t *n)
{
    *n = VP(pool)->nb_reg_shd;
    return true;
}

bool ff_vive_vkp_shader(uint64_t pool, uint64_t i, uint64_t *exists)
{
    *exists = VP(pool)->reg_shd[i].desc_pool != VK_NULL_HANDLE;
    return true;
}

bool ff_vive_vkp_free_shader(uint64_t ctx, uint64_t pool, uint64_t i)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.DestroyDescriptorPool(s->hwctx->act_dev, VP(pool)->reg_shd[i].desc_pool, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkp_free_sets(uint64_t pool, uint64_t i)
{
    av_freep(&VP(pool)->reg_shd[i].desc_sets);
    return true;
}

bool ff_vive_vkp_clear_shaders(uint64_t pool)
{
    VP(pool)->nb_reg_shd = 0;
    return true;
}

bool ff_vive_vkp_has_command(uint64_t pool, uint64_t i, uint64_t *yes)
{
    *yes = VP(pool)->cmd_buf_pools[i] != VK_NULL_HANDLE;
    return true;
}

bool ff_vive_vkp_free_command(uint64_t ctx, uint64_t pool, uint64_t i)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.FreeCommandBuffers(s->hwctx->act_dev, VP(pool)->cmd_buf_pools[i], 1, &VP(pool)->cmd_bufs[i]);
    return true;
}

bool ff_vive_vkp_free_pool(uint64_t ctx, uint64_t pool, uint64_t i)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.DestroyCommandPool(s->hwctx->act_dev, VP(pool)->cmd_buf_pools[i], s->hwctx->alloc);
    return true;
}

bool ff_vive_vkp_has_query(uint64_t pool, uint64_t *yes)
{
    *yes = VP(pool)->query_pool != VK_NULL_HANDLE;
    return true;
}

bool ff_vive_vkp_free_query(uint64_t ctx, uint64_t pool)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.DestroyQueryPool(s->hwctx->act_dev, VP(pool)->query_pool, s->hwctx->alloc);
    return true;
}

bool ff_vive_vkp_free_storage(uint64_t pool)
{
    FFVkExecPool *p = VP(pool);
    av_freep(&p->query_data); av_freep(&p->cmd_buf_pools); av_freep(&p->cmd_bufs); av_freep(&p->contexts);
    p->query_pool = VK_NULL_HANDLE; p->pool_size = 0; p->nb_queries = 0;
    p->query_results = 0; p->query_statuses = 0; p->qd_size = 0; p->query_status_stride = 0;
    return true;
}

bool ff_vive_vkp_query_data(uint64_t execution, uint64_t *ptr)
{
    *ptr = VE_ADDR(VE(execution)->query_data);
    return true;
}

bool ff_vive_vkp_empty_query(uint64_t ctx)
{
    av_log(VC(ctx), AV_LOG_ERROR, "Requested a query with a NULL query_data pointer!\n");
    return true;
}

bool ff_vive_vkp_publish_data(uint64_t slot, uint64_t ptr)
{
    *VE_PTR(void *, slot) = VE_PTR(void, ptr);
    return true;
}

bool ff_vive_vkp_effective_flags(uint64_t execution, uint64_t input, uint64_t *flags)
{
    const FFVkExecPool *p = VE(execution)->parent;
    return vive_vkpool_flags(input, p->query_64bit, p->query_statuses, VK_QUERY_RESULT_64_BIT, VK_QUERY_RESULT_WITH_STATUS_BIT_KHR, flags);
}

bool ff_vive_vkp_read_query(uint64_t ctx, uint64_t execution, uint64_t flags, uint64_t *code)
{
    FFVulkanContext *s = VC(ctx);
    FFVkExecContext *e = VE(execution);
    const FFVkExecPool *p = e->parent;
    *code = (int64_t)s->vkfn.GetQueryPoolResults(s->hwctx->act_dev, p->query_pool, e->query_idx, p->nb_queries,
                                                p->qd_size, e->query_data, p->qd_size, flags);
    return true;
}

bool ff_vive_vke_counts(uint64_t e, uint64_t *bufs, uint64_t *soft, uint64_t *frames, uint64_t *waits, uint64_t *signals, uint64_t *mirrors)
{
    FFVkExecContext *x = VE(e);
    *bufs = x->nb_buf_deps; *soft = x->nb_sw_frame_deps; *frames = x->nb_frame_deps;
    *waits = x->sem_wait_cnt; *signals = x->sem_sig_cnt; *mirrors = x->sem_sig_val_dst_cnt;
    return true;
}

bool ff_vive_vke_grow_bufs(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->buf_deps, &x->buf_deps_alloc_size, (size_t)count * sizeof(*x->buf_deps));
    if (!storage) return false;
    x->buf_deps = storage;
    return true;
}

bool ff_vive_vke_grow_soft(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->sw_frame_deps, &x->sw_frame_deps_alloc_size, (size_t)count * sizeof(*x->sw_frame_deps));
    if (!storage) return false;
    x->sw_frame_deps = storage;
    return true;
}

bool ff_vive_vke_grow_frames(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->frame_deps, &x->frame_deps_alloc_size, (size_t)count * sizeof(*x->frame_deps));
    if (!storage) return false;
    x->frame_deps = storage;
    return true;
}

bool ff_vive_vke_grow_lock(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->frame_locked, &x->frame_locked_alloc_size, (size_t)count * sizeof(*x->frame_locked));
    if (!storage) return false;
    x->frame_locked = storage;
    return true;
}

bool ff_vive_vke_grow_update(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->frame_update, &x->frame_update_alloc_size, (size_t)count * sizeof(*x->frame_update));
    if (!storage) return false;
    x->frame_update = storage;
    return true;
}

bool ff_vive_vke_grow_layout(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->layout_dst, &x->layout_dst_alloc, (size_t)count * sizeof(*x->layout_dst));
    if (!storage) return false;
    x->layout_dst = storage;
    return true;
}

bool ff_vive_vke_grow_queue(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->queue_family_dst, &x->queue_family_dst_alloc, (size_t)count * sizeof(*x->queue_family_dst));
    if (!storage) return false;
    x->queue_family_dst = storage;
    return true;
}

bool ff_vive_vke_grow_access(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->access_dst, &x->access_dst_alloc, (size_t)count * sizeof(*x->access_dst));
    if (!storage) return false;
    x->access_dst = storage;
    return true;
}

bool ff_vive_vke_grow_wait(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->sem_wait, &x->sem_wait_alloc, (size_t)count * sizeof(*x->sem_wait));
    if (!storage) return false;
    x->sem_wait = storage;
    return true;
}

bool ff_vive_vke_grow_signal(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->sem_sig, &x->sem_sig_alloc, (size_t)count * sizeof(*x->sem_sig));
    if (!storage) return false;
    x->sem_sig = storage;
    return true;
}

bool ff_vive_vke_grow_mirror(uint64_t e, uint64_t count)
{
    FFVkExecContext *x = VE(e);
    void *storage = av_fast_realloc(x->sem_sig_val_dst, &x->sem_sig_val_dst_alloc, (size_t)count * sizeof(*x->sem_sig_val_dst));
    if (!storage) return false;
    x->sem_sig_val_dst = storage;
    return true;
}

bool ff_vive_vke_buffer_at(uint64_t table, uint64_t index, uint64_t *held)
{
    *held = VE_ADDR(VE_PTR(AVBufferRef *, table)[index]);
    return true;
}

bool ff_vive_vke_buffer_ref(uint64_t raw, uint64_t *held)
{
    *held = VE_ADDR(av_buffer_ref(VE_PTR(AVBufferRef, raw)));
    return true;
}

bool ff_vive_vke_put_buffer(uint64_t e, uint64_t ptr)
{
    VE(e)->buf_deps[VE(e)->nb_buf_deps] = VE_PTR(AVBufferRef, ptr);
    return true;
}

bool ff_vive_vke_count_buffer(uint64_t e)
{
    VE(e)->nb_buf_deps++;
    return true;
}

bool ff_vive_vke_buffer_unref(uint64_t held)
{
    AVBufferRef *ref = VE_PTR(AVBufferRef, held);
    av_buffer_unref(&ref);
    return true;
}

bool ff_vive_vke_release_buffer(uint64_t e, uint64_t i)
{
    av_buffer_unref(&VE(e)->buf_deps[i]);
    return true;
}

bool ff_vive_vke_clear_bufs(uint64_t e)
{
    VE(e)->nb_buf_deps = 0;
    return true;
}

bool ff_vive_vke_clone_frame(uint64_t f, uint64_t *held)
{
    *held = VE_ADDR(av_frame_clone(VF(f)));
    return true;
}

bool ff_vive_vke_put_soft(uint64_t e, uint64_t raw)
{
    VE(e)->sw_frame_deps[VE(e)->nb_sw_frame_deps] = VF(raw);
    return true;
}

bool ff_vive_vke_count_soft(uint64_t e)
{
    VE(e)->nb_sw_frame_deps++;
    return true;
}

bool ff_vive_vke_release_soft(uint64_t e, uint64_t i)
{
    av_frame_free(&VE(e)->sw_frame_deps[i]);
    return true;
}

bool ff_vive_vke_clear_soft(uint64_t e)
{
    VE(e)->nb_sw_frame_deps = 0;
    return true;
}

bool ff_vive_vke_clear_sync(uint64_t e)
{
    FFVkExecContext *x = VE(e);
    x->nb_frame_deps = 0;
    x->sem_wait_cnt = 0; x->sem_sig_cnt = 0; x->sem_sig_val_dst_cnt = 0;
    return true;
}

bool ff_vive_vke_semaphore(uint64_t table, uint64_t i, uint64_t *sem)
{
    *sem = VE_SEM_WORD(VE_PTR(VkSemaphore, table)[i]);
    return true;
}

bool ff_vive_vke_wait_entry(uint64_t e, uint64_t sem, uint64_t value, uint64_t stages)
{
    FFVkExecContext *x = VE(e);
    x->sem_wait[x->sem_wait_cnt++] = (VkSemaphoreSubmitInfo){ .sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
        .semaphore = VE_SEM(sem), .value = value, .stageMask = stages };
    return true;
}

bool ff_vive_vke_signal_entry(uint64_t e, uint64_t sem, uint64_t value, uint64_t stages)
{
    FFVkExecContext *x = VE(e);
    x->sem_sig[x->sem_sig_cnt++] = (VkSemaphoreSubmitInfo){ .sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO,
        .semaphore = VE_SEM(sem), .value = value, .stageMask = stages };
    return true;
}

bool ff_vive_vke_mirror_entry(uint64_t e, uint64_t address)
{
    VE(e)->sem_sig_val_dst[VE(e)->sem_sig_val_dst_cnt++] = VE_PTR(uint64_t, address);
    return true;
}

bool ff_vive_vke_temp_alloc(uint64_t size, uint64_t *data)
{
    *data = VE_ADDR(av_mallocz(size));
    return true;
}

bool ff_vive_vke_temp_sems(uint64_t data, uint64_t *table, uint64_t *n)
{
    ViveExecSemaphores *t = VE_PTR(ViveExecSemaphores, data);
    *table = VE_ADDR(t->sem); *n = t->count;
    return true;
}

bool ff_vive_vke_temp_put(uint64_t data, uint64_t i, uint64_t sem)
{
    VE_PTR(ViveExecSemaphores, data)->sem[i] = VE_SEM(sem);
    return true;
}

bool ff_vive_vke_temp_count(uint64_t data, uint64_t n)
{
    VE_PTR(ViveExecSemaphores, data)->count = n;
    return true;
}

bool ff_vive_vke_temp_wrap(uint64_t ctx, uint64_t data, uint64_t size, uint64_t *held)
{
    *held = VE_ADDR(av_buffer_create(VE_PTR(uint8_t, data), size, destroy_tmp_semaphores, VC(ctx), 0));
    return true;
}

bool ff_vive_vke_temp_free(uint64_t data)
{
    av_free(VE_PTR(void, data));
    return true;
}

bool ff_vive_vke_destroy(uint64_t ctx, uint64_t sem)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.DestroySemaphore(s->hwctx->act_dev, VE_SEM(sem), s->hwctx->alloc);
    return true;
}

bool ff_vive_vke_picture(uint64_t f, uint64_t *raw)
{
    *raw = VE_ADDR(VF(f)->data[0]);
    return true;
}

bool ff_vive_vke_picture_buffer(uint64_t f, uint64_t *held)
{
    *held = VE_ADDR(VF(f)->buf[0]);
    return true;
}

bool ff_vive_vke_has_image(uint64_t raw, uint64_t i, uint64_t *yes)
{
    *yes = VI(raw)->img[i] != VK_NULL_HANDLE;
    return true;
}

bool ff_vive_vke_input_frame(uint64_t e, uint64_t j, uint64_t *f)
{
    *f = VE_ADDR(VE(e)->frame_deps[j]);
    return true;
}

bool ff_vive_vke_frame_state(uint64_t e, uint64_t j, uint64_t *f, uint64_t *locked, uint64_t *updated)
{
    FFVkExecContext *x = VE(e);
    *f = VE_ADDR(x->frame_deps[j]); *locked = x->frame_locked[j]; *updated = x->frame_update[j];
    return true;
}

bool ff_vive_vke_set_frame(uint64_t e, uint64_t f)
{
    VE(e)->frame_deps[VE(e)->nb_frame_deps] = VF(f);
    return true;
}

bool ff_vive_vke_lock_frame(uint64_t f)
{
    AVFrame *p = VF(f);
    AVHWFramesContext *frames = (AVHWFramesContext *)p->hw_frames_ctx->data;
    AVVulkanFramesContext *v = frames->hwctx;
    v->lock_frame(frames, (AVVkFrame *)p->data[0]);
    return true;
}

bool ff_vive_vke_unlock_frame(uint64_t f)
{
    AVFrame *p = VF(f);
    AVHWFramesContext *frames = (AVHWFramesContext *)p->hw_frames_ctx->data;
    AVVulkanFramesContext *v = frames->hwctx;
    v->unlock_frame(frames, (AVVkFrame *)p->data[0]);
    return true;
}

bool ff_vive_vke_count_frame(uint64_t e)
{
    FFVkExecContext *x = VE(e);
    x->frame_locked[x->nb_frame_deps] = 1; x->frame_update[x->nb_frame_deps] = 0;
    x->nb_frame_deps++;
    return true;
}

bool ff_vive_vke_clear_lock(uint64_t e, uint64_t j)
{
    VE(e)->frame_locked[j] = 0;
    return true;
}

bool ff_vive_vke_clear_update(uint64_t e, uint64_t j)
{
    VE(e)->frame_update[j] = 0;
    return true;
}

bool ff_vive_vke_per_image(uint64_t raw, uint64_t i, uint64_t *sem, uint64_t *value, uint64_t *destination)
{
    AVVkFrame *v = VI(raw);
    *sem = VE_SEM_WORD(v->sem[i]); *value = v->sem_value[i]; *destination = VE_ADDR(&v->sem_value[i]);
    return true;
}

bool ff_vive_vke_mark_barrier(uint64_t e, uint64_t j, uint64_t barrier)
{
    FFVkExecContext *x = VE(e);
    VkImageMemoryBarrier2 *b = VE_PTR(VkImageMemoryBarrier2, barrier);
    x->queue_family_dst[j] = b->dstQueueFamilyIndex; x->access_dst[j] = b->dstAccessMask;
    x->layout_dst[j] = b->newLayout; x->frame_update[j] = 1;
    return true;
}

bool ff_vive_vke_bump_barrier(uint64_t ptr)
{
    ++*VE_PTR(uint32_t, ptr);
    return true;
}

bool ff_vive_vke_apply_barrier(uint64_t e, uint64_t j, uint64_t raw, uint64_t i)
{
    FFVkExecContext *x = VE(e);
    AVVkFrame *v = VI(raw);
    v->layout[i] = x->layout_dst[j]; v->access[i] = x->access_dst[j]; v->queue_family[i] = x->queue_family_dst[j];
    return true;
}

bool ff_vive_vke_mirror_out(uint64_t sem_out, uint64_t val_out, uint64_t sem, uint64_t value)
{
    *VE_PTR(VkSemaphore, sem_out) = VE_SEM(sem);
    *VE_PTR(uint64_t, val_out) = value;
    return true;
}

bool ff_vive_vke_bump_mirror(uint64_t e, uint64_t i)
{
    ++*VE(e)->sem_sig_val_dst[i];
    return true;
}

bool ff_vive_vke_wait_fence(uint64_t ctx, uint64_t e)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.WaitForFences(s->hwctx->act_dev, 1, &VE(e)->fence, VK_TRUE, UINT64_MAX);
    return true;
}

bool ff_vive_vke_reset_fence(uint64_t ctx, uint64_t e)
{
    FFVulkanContext *s = VC(ctx);
    s->vkfn.ResetFences(s->hwctx->act_dev, 1, &VE(e)->fence);
    return true;
}

bool ff_vive_vke_begin(uint64_t ctx, uint64_t e, uint64_t *code)
{
    VkCommandBufferBeginInfo b = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                                   .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
    *code = (int64_t)VC(ctx)->vkfn.BeginCommandBuffer(VE(e)->buf, &b);
    return true;
}

bool ff_vive_vke_queries(uint64_t e, uint64_t *count)
{
    *count = VE(e)->parent->nb_queries;
    return true;
}

bool ff_vive_vke_reset_queries(uint64_t ctx, uint64_t e)
{
    FFVkExecContext *x = VE(e);
    VC(ctx)->vkfn.CmdResetQueryPool(x->buf, x->parent->query_pool, x->query_idx, x->parent->nb_queries);
    return true;
}

bool ff_vive_vke_end_commands(uint64_t ctx, uint64_t e, uint64_t *code)
{
    *code = (int64_t)VC(ctx)->vkfn.EndCommandBuffer(VE(e)->buf);
    return true;
}

bool ff_vive_vke_lock_queue(uint64_t ctx, uint64_t e)
{
#if FF_API_VULKAN_SYNC_QUEUES
    FF_DISABLE_DEPRECATION_WARNINGS
    VC(ctx)->hwctx->lock_queue(VC(ctx)->device, VE(e)->qf, VE(e)->qi);
    FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_vke_queue_submit(uint64_t ctx, uint64_t e, uint64_t job, uint64_t *code)
{
    FFVkExecContext *x = VE(e);
    *code = (int64_t)VC(ctx)->vkfn.QueueSubmit2(x->queue, 1, &VE_PTR(ViveExecSubmit, job)->info, x->fence);
    return true;
}

bool ff_vive_vke_unlock_queue(uint64_t ctx, uint64_t e)
{
#if FF_API_VULKAN_SYNC_QUEUES
    FF_DISABLE_DEPRECATION_WARNINGS
    VC(ctx)->hwctx->unlock_queue(VC(ctx)->device, VE(e)->qf, VE(e)->qi);
    FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_vke_fence_state(uint64_t e, uint64_t *state)
{
    *state = VE(e)->had_submission;
    return true;
}

bool ff_vive_vke_mark_fence(uint64_t e, uint64_t state)
{
    VE(e)->had_submission = state;
    return true;
}

bool ff_vive_vke_diagnostic(uint64_t ctx, uint64_t phase, uint64_t code)
{
    static const char *const cases[] = { "Failed to start command recoding: %s\n", "Unable to finish command buffer: %s\n",
                                         "Unable to submit command buffer: %s\n" };
    av_log(VC(ctx), AV_LOG_ERROR, cases[phase], ff_vk_ret2str((VkResult)code));
    return true;
}

static void vke_pool_close(FFVulkanContext *s, FFVkExecPool *p)
{
    av_assert0(vive_vkpool_close(VE_ADDR(s), VE_ADDR(p)));
}
int ff_vk_exec_pool_init(FFVulkanContext *s, AVVulkanDeviceQueueFamily *qf, FFVkExecPool *pool, int contexts,
                         int queries, VkQueryType kind, int wide, const void *chain)
{
    uint64_t rc;
    av_assert0(vive_vkpool_open(VE_ADDR(s), VE_ADDR(pool), (int64_t)contexts, (int64_t)queries, kind, wide,
                                VE_ADDR(chain), qf->idx, qf->num, VK_QUERY_TYPE_VIDEO_ENCODE_FEEDBACK_KHR,
                                VK_QUERY_TYPE_RESULT_STATUS_ONLY_KHR, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
VkResult ff_vk_exec_get_query(FFVulkanContext *s, FFVkExecContext *e, void **data, VkQueryResultFlagBits flags)
{
    uint64_t rc;
    av_assert0(vive_vkpool_query(VE_ADDR(s), VE_ADDR(e), VE_ADDR(data), flags, VK_INCOMPLETE, &rc));
    return (VkResult)rc;
}
FFVkExecContext *ff_vk_exec_get(FFVulkanContext *s, FFVkExecPool *p)
{
    uint64_t out;
    av_assert0(vive_vkpool_get(VE_ADDR(p), &out));
    return VE_PTR(FFVkExecContext, out);
}
void ff_vk_exec_wait(FFVulkanContext *s, FFVkExecContext *e)
{
    av_assert0(vive_vkexec_wait(VE_ADDR(s), VE_ADDR(e)));
}
int ff_vk_exec_start(FFVulkanContext *s, FFVkExecContext *e)
{
    uint64_t rc;
    av_assert0(vive_vkexec_start(VE_ADDR(s), VE_ADDR(e), AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
void ff_vk_exec_discard_deps(FFVulkanContext *s, FFVkExecContext *e)
{
    av_assert0(vive_vkexec_discard(VE_ADDR(e)));
}
int ff_vk_exec_add_dep_buf(FFVulkanContext *s, FFVkExecContext *e, AVBufferRef **refs, int count, int ref)
{
    uint64_t rc;
    av_assert0(vive_vkexec_buffers(VE_ADDR(e), VE_ADDR(refs), (int64_t)count, ref, AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_exec_add_dep_sw_frame(FFVulkanContext *s, FFVkExecContext *e, AVFrame *frame)
{
    uint64_t rc;
    av_assert0(vive_vkexec_softframe(VE_ADDR(e), VE_ADDR(frame), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_exec_add_dep_wait_sem(FFVulkanContext *s, FFVkExecContext *e, VkSemaphore sem, uint64_t value,
                                VkPipelineStageFlagBits2 stage)
{
    uint64_t rc;
    av_assert0(vive_vkexec_wait_sem(VE_ADDR(e), VE_SEM_WORD(sem), value, stage, AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_exec_add_dep_bool_sem(FFVulkanContext *s, FFVkExecContext *e, VkSemaphore *sems, int count,
                                VkPipelineStageFlagBits2 stage, int wait)
{
    uint64_t rc;
    av_assert0(vive_vkexec_binary(VE_ADDR(s), VE_ADDR(e), VE_ADDR(sems), (int64_t)count, stage, wait,
                                  sizeof(ViveExecSemaphores), sizeof(VkSemaphore), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_exec_add_dep_frame(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f,
                             VkPipelineStageFlagBits2 wait, VkPipelineStageFlagBits2 signal)
{
    uint64_t rc;
    av_assert0(vive_vkexec_frame(VE_ADDR(e), VE_ADDR(f), wait, signal, FF_ARRAY_ELEMS(((AVVkFrame *)0)->img),
                                 AVERROR(ENOMEM), &rc));
    return (int)rc;
}
void ff_vk_exec_update_frame(FFVulkanContext *s, FFVkExecContext *e, AVFrame *f,
                             VkImageMemoryBarrier2 *barrier, uint32_t *count)
{
    av_assert0(vive_vkexec_update(VE_ADDR(e), VE_ADDR(f), VE_ADDR(barrier), VE_ADDR(count)));
}
int ff_vk_exec_mirror_sem_value(FFVulkanContext *s, FFVkExecContext *e, VkSemaphore *sem, uint64_t *value, AVFrame *f)
{
    uint64_t rc;
    av_assert0(vive_vkexec_mirror(VE_ADDR(e), VE_ADDR(sem), VE_ADDR(value), VE_ADDR(f), AVERROR(EINVAL), AVERROR(ENOMEM), &rc));
    return (int)rc;
}
int ff_vk_exec_submit(FFVulkanContext *s, FFVkExecContext *e)
{
    ViveExecSubmit plan = { .command = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = e->buf },
        .info = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2, .commandBufferInfoCount = 1,
                  .pWaitSemaphoreInfos = e->sem_wait, .waitSemaphoreInfoCount = e->sem_wait_cnt,
                  .pSignalSemaphoreInfos = e->sem_sig, .signalSemaphoreInfoCount = e->sem_sig_cnt } };
    uint64_t rc;
    plan.info.pCommandBufferInfos = &plan.command;
    av_assert0(vive_vkexec_submit(VE_ADDR(s), VE_ADDR(e), VE_ADDR(&plan), FF_ARRAY_ELEMS(((AVVkFrame *)0)->img),
                                  AVERROR_EXTERNAL, &rc));
    return (int)rc;
}
#undef VE_PTR
#undef VE_ADDR
#undef VC
#undef VP
#undef VE
#undef VF
#undef VI
#undef VE_SEM
#undef VE_SEM_WORD
