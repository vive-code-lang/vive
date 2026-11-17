/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_avmemory.h"

#define VIVE_MEM_POISON (CONFIG_MEMORY_POISONING ? FF_MEMORY_POISON : 0)

void av_max_alloc(size_t size)
{
    atomic_store_explicit(&max_alloc_size, size, memory_order_relaxed);
}
bool ff_vmem_limit(uint64_t *value)
{
    *value = atomic_load_explicit(&max_alloc_size, memory_order_relaxed);
    return true;
}

/* The build selects the platform's native aligned allocator. Policy about
 * zero-size results, allocation limits and initialization lives in Surface. */
bool ff_vmem_raw(uint64_t mode, uint64_t old, uint64_t size, uint64_t *address)
{
    void *ptr = NULL;
    if (mode) {
#if HAVE_ALIGNED_MALLOC
        ptr = _aligned_realloc((void *)(uintptr_t)old, size, ALIGN);
#else
        ptr = realloc((void *)(uintptr_t)old, size);
#endif
    } else {
#if HAVE_POSIX_MEMALIGN
        if (size && posix_memalign(&ptr, ALIGN, size)) ptr = NULL;
#elif HAVE_ALIGNED_MALLOC
        ptr = _aligned_malloc(size, ALIGN);
#elif HAVE_MEMALIGN && defined(__DJGPP__)
        ptr = memalign(size, ALIGN);
#elif HAVE_MEMALIGN
        ptr = memalign(ALIGN, size);
#else
        ptr = malloc(size);
#endif
    }
    *address = (uintptr_t)ptr;
    return true;
}
void av_free(void *p)
{
#if HAVE_ALIGNED_MALLOC
    _aligned_free(p);
#else
    free(p);
#endif
}
bool ff_vmem_request(uint64_t mode, uint64_t old, uint64_t size, uint64_t *address)
{
    void *p = mode == 2 ? av_realloc((void *)(uintptr_t)old, size) :
              mode == 1 ? av_mallocz(size) : av_malloc(size);
    *address = (uintptr_t)p;
    return true;
}
bool ff_vmem_release(uint64_t address) { av_free((void *)(uintptr_t)address); return true; }
bool ff_vmem_paint(uint64_t address, uint64_t size, uint64_t value)
{
    return vive_avmem_fill((void *)(uintptr_t)address, size, value);
}
bool ff_vmem_transfer(uint64_t dst, uint64_t src, uint64_t size)
{
    return vive_avmem_copy((const void *)(uintptr_t)src, size, (void *)(uintptr_t)dst, size);
}
bool ff_vmem_get_slot(uint64_t slot, uint64_t *address)
{
    void *ptr;
    memcpy(&ptr, (const void *)(uintptr_t)slot, sizeof(ptr));
    *address = (uintptr_t)ptr;
    return true;
}
bool ff_vmem_put_slot(uint64_t slot, uint64_t address)
{
    void *ptr = (void *)(uintptr_t)address;
    memcpy((void *)(uintptr_t)slot, &ptr, sizeof(ptr));
    return true;
}
bool ff_vmem_get_count(uint64_t slot, uint64_t *count)
{
    *count = *(const int *)(uintptr_t)slot;
    return true;
}
bool ff_vmem_put_count(uint64_t slot, uint64_t count)
{
    *(int *)(uintptr_t)slot = (int)count;
    return true;
}
bool ff_vmem_put_capacity(uint64_t slot, uint64_t capacity)
{
    *(unsigned *)(uintptr_t)slot = (unsigned)capacity;
    return true;
}

static void *mem_allocate(int mode, void *old, size_t size)
{
    uint64_t addr;
    av_assert0(vive_avmem_allocate(mode, (uintptr_t)old, size, VIVE_MEM_POISON, &addr));
    return (void *)(uintptr_t)addr;
}
void *av_malloc(size_t size) { return mem_allocate(0, NULL, size); }
void *av_realloc(void *ptr, size_t size) { return mem_allocate(1, ptr, size); }
void *av_mallocz(size_t size)
{
    uint64_t addr;
    av_assert0(vive_avmem_zeroed(size, &addr));
    return (void *)(uintptr_t)addr;
}
void av_freep(void *slot) { av_assert0(vive_avmem_drop_slot((uintptr_t)slot)); }
static void *mem_array(unsigned mode, void *old, size_t n, size_t width)
{
    uint64_t addr;
    av_assert0(vive_avmem_array(mode, (uintptr_t)old, n, width, SIZE_MAX, &addr));
    return (void *)(uintptr_t)addr;
}
void *av_malloc_array(size_t n, size_t size) { return mem_array(0, NULL, n, size); }
void *av_calloc(size_t n, size_t size) { return mem_array(1, NULL, n, size); }
void *av_realloc_array(void *ptr, size_t n, size_t size) { return mem_array(2, ptr, n, size); }
void *av_realloc_f(void *ptr, size_t n, size_t size) { return mem_array(3, ptr, n, size); }
int av_reallocp(void *slot, size_t size)
{
    uint64_t ok;
    av_assert0(vive_avmem_resize_slot((uintptr_t)slot, size, &ok));
    return ok ? 0 : AVERROR(ENOMEM);
}
int av_reallocp_array(void *slot, size_t n, size_t width)
{
    uint64_t ok;
    av_assert0(vive_avmem_resize_array_slot((uintptr_t)slot, n, width, SIZE_MAX, &ok));
    return ok ? 0 : AVERROR(ENOMEM);
}
static void *mem_clone(const void *src, size_t length, int text)
{
    uint64_t addr;
    av_assert0(vive_avmem_clone((uintptr_t)src, length, text, SIZE_MAX, &addr));
    return (void *)(uintptr_t)addr;
}
void *av_memdup(const void *src, size_t size) { return mem_clone(src, size, 0); }
char *av_strdup(const char *s) { return mem_clone(s, s ? strlen(s) : 0, 1); }
char *av_strndup(const char *s, size_t len)
{
    const char *end = s ? memchr(s, 0, len) : NULL;
    return mem_clone(s, end ? (size_t)(end - s) : len, 1);
}
static void *mem_append(int mode, void *table, int *count, size_t width, const void *src)
{
    uint64_t addr;
    av_assert0(vive_avmem_append(mode, (uintptr_t)table, (uintptr_t)count, width,
                                 (uintptr_t)src, VIVE_MEM_POISON, &addr));
    return (void *)(uintptr_t)addr;
}
int av_dynarray_add_nofree(void *tab, int *n, void *elem)
{
    return mem_append(0, tab, n, sizeof(void *), elem) ? 0 : AVERROR(ENOMEM);
}
void av_dynarray_add(void *tab, int *n, void *elem) { mem_append(1, tab, n, sizeof(void *), elem); }

static void *mem_fast(int mode, void *arg, unsigned *capacity, size_t wanted)
{
    uint64_t addr;
    av_assert0(vive_avmem_fast(mode, (uintptr_t)arg, (uintptr_t)capacity, *capacity, wanted, SIZE_MAX, &addr));
    return (void *)(uintptr_t)addr;
}
