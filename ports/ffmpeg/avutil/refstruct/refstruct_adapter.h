/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_refstruct.h"
#define RS_ADDR(p) ((uint64_t)(uintptr_t)(p))
#define RS_PTR(p) ((void *)(uintptr_t)(p))

typedef struct RefStructInit {
    AVRefStructOpaque opaque;
    void (*free_cb)(AVRefStructOpaque, void *);
} RefStructInit;
typedef struct RefStructPoolInit {
    size_t size;
    AVRefStructOpaque opaque;
    int (*init)(AVRefStructOpaque, void *);
    void (*reset)(AVRefStructOpaque, void *);
    void (*free_entry)(AVRefStructOpaque, void *);
    void (*free_pool)(AVRefStructOpaque);
} RefStructPoolInit;

bool ff_vive_rs_mem_new(uint64_t job, uint64_t extent, uint64_t *ptr)
{
    const RefStructInit *init = RS_PTR(job);
    RefCount *ref = av_malloc(extent);
    if (!ref) return false;
    refcount_init(ref, init->opaque, init->free_cb);
    *ptr = RS_ADDR(get_userdata(ref));
    return true;
}
bool ff_vive_rs_mem_free(uint64_t ptr)
{
    av_free(get_refcount(RS_PTR(ptr)));
    return true;
}
bool ff_vive_rs_paint(uint64_t ptr, uint64_t size) { return vive_refstruct_zero(RS_PTR(ptr), size); }
bool ff_vive_rs_slot_get(uint64_t slot, uint64_t *ptr)
{
    void *obj;
    memcpy(&obj, RS_PTR(slot), sizeof(obj));
    *ptr = RS_ADDR(obj);
    return true;
}
bool ff_vive_rs_slot_set(uint64_t slot, uint64_t ptr)
{
    void *obj = RS_PTR(ptr);
    memcpy(RS_PTR(slot), &obj, sizeof(obj));
    return true;
}
bool ff_vive_rs_count_add(uint64_t ptr)
{
    atomic_fetch_add_explicit(&get_refcount(RS_PTR(ptr))->refcount, 1, memory_order_relaxed);
    return true;
}
bool ff_vive_rs_count_sub(uint64_t ptr, uint64_t *prior)
{
    *prior = atomic_fetch_sub_explicit(&get_refcount(RS_PTR(ptr))->refcount, 1, memory_order_acq_rel);
    return true;
}
bool ff_vive_rs_count_read(uint64_t ptr, uint64_t *count)
{
    const RefCount *ref = cget_refcount(RS_PTR(ptr));
    *count = atomic_load_explicit((atomic_uintptr_t *)&ref->refcount, memory_order_acquire);
    return true;
}
bool ff_vive_rs_user_finalizer(uint64_t ptr)
{
    void *obj = RS_PTR(ptr);
    RefCount *ref = get_refcount(obj);
    if (ref->free_cb) ref->free_cb(ref->opaque, obj);
    return true;
}
bool ff_vive_rs_allocation_finalizer(uint64_t ptr)
{
    RefCount *ref = get_refcount(RS_PTR(ptr));
    ref->free(ref);
    return true;
}

void *av_refstruct_alloc_ext_c(size_t size, unsigned flags, AVRefStructOpaque opaque,
                               void (*free_cb)(AVRefStructOpaque, void *))
{
    RefStructInit init = { opaque, free_cb };
    uint64_t ptr;
    return vive_refstruct_alloc(RS_ADDR(&init), size, flags, REFCOUNT_OFFSET, SIZE_MAX, &ptr) ? RS_PTR(ptr) : NULL;
}
void av_refstruct_unref(void *slot) { av_assert0(vive_refstruct_unref(RS_ADDR(slot))); }
void av_refstruct_replace(void *dst, const void *src)
{
    av_assert0(vive_refstruct_replace(RS_ADDR(dst), RS_ADDR(src)));
}
const void *av_refstruct_ref_c(const void *obj)
{
    uint64_t ptr;
    av_assert0(vive_refstruct_hold(RS_ADDR(obj), &ptr));
    return RS_PTR(ptr);
}
void *av_refstruct_ref(void *obj) { return (void *)av_refstruct_ref_c(obj); }
int av_refstruct_exclusive(const void *obj)
{
    uint64_t exclusive;
    av_assert0(vive_refstruct_exclusive(RS_ADDR(obj), &exclusive));
    return exclusive;
}

static void rs_root_release(void *header)
{
    av_assert0(vive_refstruct_release_pool(RS_ADDR(get_userdata(header))));
}
static void rs_pool_close(AVRefStructOpaque unused, void *pool) { av_assert0(vive_refstruct_close_pool(RS_ADDR(pool))); }
static void rs_entry_release(void *header)
{
    RefCount *ref = header;
    av_assert0(vive_refstruct_return_entry(RS_ADDR(ref->opaque.nc), RS_ADDR(get_userdata(ref))));
}
static void rs_entry_reset(AVRefStructOpaque opaque, void *obj)
{
    AVRefStructPool *pool = opaque.nc;
    pool->reset_cb(pool->opaque, obj);
}
static AVRefStructPool *rs_pool(uint64_t p) { return RS_PTR(p); }
static uint64_t rs_payload(RefCount *head) { return head ? RS_ADDR(get_userdata(head)) : 0; }
bool ff_vive_rs_pool_shell(uint64_t job, uint64_t entry_flags, uint64_t policy, uint64_t *ptr)
{
    const RefStructPoolInit *init = RS_PTR(job);
    AVRefStructPool *pool = av_refstruct_alloc_ext(sizeof(*pool), 0, NULL, rs_pool_close);
    if (!pool) return false;
    get_refcount(pool)->free = rs_root_release;
    pool->size = init->size;
    pool->opaque = init->opaque;
    pool->init_cb = init->init;
    pool->reset_cb = init->reset;
    pool->free_entry_cb = init->free_entry;
    pool->free_cb = init->free_pool;
    pool->entry_flags = entry_flags;
    pool->pool_flags = policy;
    atomic_init(&pool->refcount, 1);
    *ptr = RS_ADDR(pool);
    return true;
}
bool ff_vive_rs_pool_init_mutex(uint64_t p) { return !ff_mutex_init(&rs_pool(p)->mutex, NULL); }
bool ff_vive_rs_pool_lock(uint64_t p) { ff_mutex_lock(&rs_pool(p)->mutex); return true; }
bool ff_vive_rs_pool_unlock(uint64_t p) { ff_mutex_unlock(&rs_pool(p)->mutex); return true; }
bool ff_vive_rs_pool_destroy_mutex(uint64_t p) { ff_mutex_destroy(&rs_pool(p)->mutex); return true; }
bool ff_vive_rs_pool_shape(uint64_t p, uint64_t *size, uint64_t *flags)
{
    *size = rs_pool(p)->size;
    *flags = rs_pool(p)->pool_flags;
    return true;
}
bool ff_vive_rs_pool_count_add(uint64_t p)
{
    atomic_fetch_add_explicit(&rs_pool(p)->refcount, 1, memory_order_relaxed);
    return true;
}
bool ff_vive_rs_pool_count_sub(uint64_t p, uint64_t *prior)
{
    *prior = atomic_fetch_sub_explicit(&rs_pool(p)->refcount, 1, memory_order_acq_rel);
    return true;
}
bool ff_vive_rs_pool_finalizer(uint64_t p)
{
    AVRefStructPool *pool = rs_pool(p);
    if (pool->free_cb) pool->free_cb(pool->opaque);
    return true;
}
bool ff_vive_rs_pool_head(uint64_t p, uint64_t *entry)
{
    AVRefStructPool *pool = rs_pool(p);
    ff_assert(!pool->uninited);
    *entry = rs_payload(pool->available_entries);
    return true;
}
bool ff_vive_rs_pool_reuse(uint64_t p, uint64_t ptr)
{
    AVRefStructPool *pool = rs_pool(p);
    RefCount *ref = get_refcount(RS_PTR(ptr));
    ref->opaque.nc = pool;
    atomic_init(&ref->refcount, 1);
    return true;
}
bool ff_vive_rs_pool_new_entry(uint64_t p, uint64_t *ptr)
{
    AVRefStructPool *pool = rs_pool(p);
    void *obj = av_refstruct_alloc_ext(pool->size, pool->entry_flags, pool, pool->reset_cb ? rs_entry_reset : NULL);
    if (!obj) return false;
    get_refcount(obj)->free = rs_entry_release;
    *ptr = RS_ADDR(obj);
    return true;
}
bool ff_vive_rs_pool_initialize(uint64_t p, uint64_t obj, uint64_t *status)
{
    AVRefStructPool *pool = rs_pool(p);
    *status = pool->init_cb ? (int64_t)pool->init_cb(pool->opaque, RS_PTR(obj)) : 0;
    return true;
}
bool ff_vive_rs_pool_reset_entry(uint64_t p, uint64_t obj)
{
    AVRefStructPool *pool = rs_pool(p);
    pool->reset_cb(pool->opaque, RS_PTR(obj));
    return true;
}
bool ff_vive_rs_pool_entry_finalizer(uint64_t p, uint64_t obj)
{
    AVRefStructPool *pool = rs_pool(p);
    if (pool->free_entry_cb) pool->free_entry_cb(pool->opaque, RS_PTR(obj));
    return true;
}
bool ff_vive_rs_pool_closed(uint64_t p, uint64_t *yes) { *yes = rs_pool(p)->uninited; return true; }
bool ff_vive_rs_pool_store_head(uint64_t p, uint64_t ptr)
{
    rs_pool(p)->available_entries = ptr ? get_refcount(RS_PTR(ptr)) : NULL;
    return true;
}
bool ff_vive_rs_pool_store_next(uint64_t ptr, uint64_t next)
{
    get_refcount(RS_PTR(ptr))->opaque.nc = next ? get_refcount(RS_PTR(next)) : NULL;
    return true;
}
bool ff_vive_rs_pool_mark_closed(uint64_t p)
{
    ff_assert(!rs_pool(p)->uninited);
    rs_pool(p)->uninited = 1;
    return true;
}
bool ff_vive_rs_pool_next(uint64_t ptr, uint64_t *next)
{
    *next = rs_payload(get_refcount(RS_PTR(ptr))->opaque.nc);
    return true;
}

void *av_refstruct_pool_get(AVRefStructPool *pool)
{
    uint64_t ptr;
    return vive_refstruct_get(RS_ADDR(pool), &ptr) ? RS_PTR(ptr) : NULL;
}
AVRefStructPool *av_refstruct_pool_alloc_ext_c(size_t size, unsigned flags, AVRefStructOpaque opaque,
                                               int (*init)(AVRefStructOpaque, void *),
                                               void (*reset)(AVRefStructOpaque, void *),
                                               void (*free_entry)(AVRefStructOpaque, void *),
                                               void (*free_pool)(AVRefStructOpaque))
{
    uint64_t result;
    RefStructPoolInit job = { size, opaque, init, reset, free_entry, free_pool };
    return vive_refstruct_open_pool(RS_ADDR(&job), flags, !!reset, !!free_entry, &result) ? RS_PTR(result) : NULL;
}
AVRefStructPool *av_refstruct_pool_alloc(size_t size, unsigned flags)
{
    return av_refstruct_pool_alloc_ext(size, flags, NULL, NULL, NULL, NULL, NULL);
}
#undef RS_PTR
#undef RS_ADDR
