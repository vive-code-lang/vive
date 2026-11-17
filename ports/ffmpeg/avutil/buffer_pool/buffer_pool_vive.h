/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_POOL_ROOTS
#define VIVE_POOL_ROOTS <vive_buffer_pool.h>
#endif
#include VIVE_POOL_ROOTS

typedef AVBufferRef *(*PoolAlloc)(size_t);
typedef AVBufferRef *(*PoolAlloc2)(void *,size_t);
typedef void (*PoolFree)(void *);
static inline AVBufferPool *native_pool(uint64_t p) { return (AVBufferPool *)(uintptr_t)p; }
static inline BufferPoolEntry *native_entry(uint64_t p) { return (BufferPoolEntry *)(uintptr_t)p; }
static inline AVBufferRef *native_reference(uint64_t p) { return (AVBufferRef *)(uintptr_t)p; }

static void ff_vive_pool_release_buffer(void *opaque,uint8_t *data)
{
    uint64_t result;
    av_assert0(vive_pool_return((uintptr_t)opaque,&result));
}

bool ff_vive_pool_shell_new(uint64_t *ptr)
{
    AVBufferPool *pool=av_mallocz(sizeof(*pool));
    *ptr=(uintptr_t)pool;
    return pool!=NULL;
}
bool ff_vive_pool_shell_abandon(uint64_t ptr)
{
    av_free(native_pool(ptr));
    return true;
}
bool ff_vive_pool_init_mutex(uint64_t ptr)
{
    return !ff_mutex_init(&native_pool(ptr)->mutex,NULL);
}
bool ff_vive_pool_configure(uint64_t ptr,uint64_t size,uint64_t opaque,uint64_t simple,uint64_t contextual,uint64_t done)
{
    AVBufferPool *pool=native_pool(ptr);
    pool->size=size;
    pool->opaque=(void *)(uintptr_t)opaque;
    pool->alloc=simple ? (PoolAlloc)(uintptr_t)simple : av_buffer_alloc;
    pool->alloc2=(PoolAlloc2)(uintptr_t)contextual;
    pool->pool_free=(PoolFree)(uintptr_t)done;
    atomic_init(&pool->refcount,1);
    return true;
}
bool ff_vive_pool_lock(uint64_t ptr) { ff_mutex_lock(&native_pool(ptr)->mutex);return true; }
bool ff_vive_pool_unlock(uint64_t ptr) { ff_mutex_unlock(&native_pool(ptr)->mutex);return true; }
bool ff_vive_pool_destroy_mutex(uint64_t ptr) { ff_mutex_destroy(&native_pool(ptr)->mutex);return true; }
bool ff_vive_pool_cache_head(uint64_t ptr,uint64_t *entry)
{
    *entry=(uintptr_t)native_pool(ptr)->pool;
    return true;
}
bool ff_vive_pool_cache_pop(uint64_t ptr,uint64_t *out)
{
    AVBufferPool *pool=native_pool(ptr);
    BufferPoolEntry *head=pool->pool;
    if (head) pool->pool=head->next;
    *out=(uintptr_t)head;
    return true;
}
bool ff_vive_pool_free_data(uint64_t ptr)
{
    BufferPoolEntry *entry=native_entry(ptr);
    entry->free(entry->opaque,entry->data);
    return true;
}
bool ff_vive_pool_free_entry(uint64_t ptr)
{
    BufferPoolEntry *entry=native_entry(ptr);
    av_freep(&entry);
    return true;
}
bool ff_vive_pool_finalize(uint64_t ptr)
{
    AVBufferPool *pool=native_pool(ptr);
    if (pool->pool_free) pool->pool_free(pool->opaque);
    return true;
}
bool ff_vive_pool_free_shell(uint64_t ptr)
{
    AVBufferPool *pool=native_pool(ptr);
    av_freep(&pool);
    return true;
}
bool ff_vive_pool_count_down(uint64_t ptr,uint64_t *old)
{
    *old=atomic_fetch_sub_explicit(&native_pool(ptr)->refcount,1,memory_order_acq_rel);
    return true;
}
bool ff_vive_pool_count_up(uint64_t ptr)
{
    atomic_fetch_add_explicit(&native_pool(ptr)->refcount,1,memory_order_relaxed);
    return true;
}
bool ff_vive_pool_claim_slot(uint64_t ptr,uint64_t *out)
{
    AVBufferPool **slot=(AVBufferPool **)(uintptr_t)ptr;
    *out=slot ? (uintptr_t)*slot : 0;
    if (slot && *slot) *slot=NULL;
    return true;
}
bool ff_vive_pool_entry_pool(uint64_t ptr,uint64_t *pool)
{
    *pool=(uintptr_t)native_entry(ptr)->pool;
    return true;
}
bool ff_vive_pool_cache_push(uint64_t ptr,uint64_t node)
{
    AVBufferPool *pool=native_pool(ptr);
    BufferPoolEntry *entry=native_entry(node);
    entry->next=pool->pool;
    pool->pool=entry;
    return true;
}
bool ff_vive_pool_allocator_kind(uint64_t ptr,uint64_t *contextual)
{
    *contextual=native_pool(ptr)->alloc2!=NULL;
    return true;
}
bool ff_vive_pool_alloc_simple(uint64_t ptr,uint64_t *ref)
{
    AVBufferPool *pool=native_pool(ptr);
    AVBufferRef *r=pool->alloc(pool->size);
    *ref=(uintptr_t)r;
    return r!=NULL;
}
bool ff_vive_pool_alloc_context(uint64_t ptr,uint64_t *ref)
{
    AVBufferPool *pool=native_pool(ptr);
    AVBufferRef *r=pool->alloc2(pool->opaque,pool->size);
    *ref=(uintptr_t)r;
    return r!=NULL;
}
bool ff_vive_pool_entry_new(uint64_t *out)
{
    BufferPoolEntry *p=av_mallocz(sizeof(*p));
    *out=(uintptr_t)p;
    return p!=NULL;
}
bool ff_vive_pool_bind_entry(uint64_t ptr,uint64_t node,uint64_t ref)
{
    AVBuffer *b=native_reference(ref)->buffer;
    BufferPoolEntry *entry=native_entry(node);
    entry->data=b->data;
    entry->opaque=b->opaque;
    entry->free=b->free;
    entry->pool=native_pool(ptr);
    b->opaque=entry;
    b->free=ff_vive_pool_release_buffer;
    return true;
}
bool ff_vive_pool_discard_ref(uint64_t ptr)
{
    AVBufferRef *ref=native_reference(ptr);
    av_buffer_unref(&ref);
    return true;
}
bool ff_vive_pool_attach_cached(uint64_t ptr,uint64_t node,uint64_t *out)
{
    BufferPoolEntry *entry=native_entry(node);
    AVBufferRef *r;
    memset(&entry->buffer,0,sizeof(entry->buffer));
    r=buffer_create(&entry->buffer,entry->data,native_pool(ptr)->size,ff_vive_pool_release_buffer,entry,0);
    *out=(uintptr_t)r;
    return r!=NULL;
}
bool ff_vive_pool_commit_cached(uint64_t ptr,uint64_t node)
{
    AVBufferPool *pool=native_pool(ptr);
    BufferPoolEntry *entry=native_entry(node);
    pool->pool=entry->next;
    entry->next=NULL;
    entry->buffer.flags_internal|=BUFFER_FLAG_NO_FREE;
    return true;
}
bool ff_vive_pool_ref_entry(uint64_t ptr,uint64_t *entry)
{
    *entry=(uintptr_t)native_reference(ptr)->buffer->opaque;
    return true;
}
bool ff_vive_pool_user_data(uint64_t node,uint64_t *opaque)
{
    *opaque=(uintptr_t)native_entry(node)->opaque;
    return true;
}

AVBufferPool *av_buffer_pool_init(size_t size,PoolAlloc alloc)
{
    uint64_t out;
    return vive_pool_init(size,0,(uintptr_t)alloc,0,0,&out) ? native_pool(out) : NULL;
}
AVBufferPool *av_buffer_pool_init2(size_t size,void *opaque,PoolAlloc2 alloc,PoolFree done)
{
    uint64_t out;
    return vive_pool_init(size,(uintptr_t)opaque,0,(uintptr_t)alloc,(uintptr_t)done,&out) ? native_pool(out) : NULL;
}
AVBufferRef *av_buffer_pool_get(AVBufferPool *pool)
{
    uint64_t out;
    return vive_pool_get((uintptr_t)pool,&out) ? native_reference(out) : NULL;
}
void av_buffer_pool_uninit(AVBufferPool **pool)
{
    uint64_t out;
    av_assert0(vive_pool_uninit((uintptr_t)pool,&out));
}
void *av_buffer_pool_buffer_get_opaque(const AVBufferRef *ref)
{
    uint64_t out;
    av_assert0(vive_pool_opaque((uintptr_t)ref,&out));
    return (void *)(uintptr_t)out;
}
