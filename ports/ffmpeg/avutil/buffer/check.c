/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "config.h"
#include <assert.h>
#include <limits.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if HAVE_PTHREADS
#include <pthread.h>
#endif
#include "libavutil/buffer.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

struct Finalizer {
    AVBufferRef **slot;
    int called;
};

static void observe_release(void *opaque, uint8_t *bytes)
{
    struct Finalizer *f = opaque;
    assert(!f->slot || !*f->slot);
    f->called++;
    av_free(bytes);
}

static void buffers(void)
{
    struct Finalizer f = {0};
    uint8_t *input = av_malloc(37);
    for (unsigned i = 0; i < 37; i++) input[i] = 5 + 11*i;
    AVBufferRef *a = av_buffer_create(input, 37, observe_release, &f, 0);
    assert(a && av_buffer_get_opaque(a) == &f && av_buffer_is_writable(a));
    AVBufferRef *b = av_buffer_ref(a);
    assert(b && av_buffer_get_ref_count(a) == 2 && !av_buffer_is_writable(b));
    b->data += 3;
    b->size = 23;
    AVBufferRef *view = av_buffer_ref(a);
    assert(view && !av_buffer_replace(&view, b));
    assert(view->data == b->data && view->size == 23 && av_buffer_get_ref_count(a) == 3);

    av_max_alloc(1);
    assert(!av_buffer_ref(a));
    assert(av_buffer_make_writable(&b) == AVERROR(ENOMEM));
    assert(b->data == input + 3 && av_buffer_get_ref_count(a) == 3);
    av_max_alloc(INT_MAX);
    assert(!av_buffer_make_writable(&b) && av_buffer_is_writable(b) && b->size == 23);
    assert(b->data != input + 3 && !memcmp(input + 3, b->data, b->size));
    fwrite(b->data, 1, b->size, stdout);
    b->data[4] = 69;
    assert(input[7] != 69 && !av_buffer_realloc(&b, 43));
    fwrite(b->data, 1, 23, stdout);
    av_buffer_unref(&view);
    f.slot = &a;
    assert(!av_buffer_replace(&a, b));
    assert(f.called == 1 && a->data == b->data && av_buffer_get_ref_count(b) == 2);
    assert(!av_buffer_replace(&b, NULL) && !b && av_buffer_is_writable(a));
    av_buffer_unref(&a);

    AVBufferRef *zero = av_buffer_allocz(64);
    assert(zero);
    for (int i = 0; i < 64; i++) assert(!zero->data[i]);
    av_buffer_unref(&zero);
    assert(!av_buffer_realloc(&zero, 17));
    memset(zero->data, 0x3d, 17);
    assert(!av_buffer_realloc(&zero, 63) && zero->size == 63);
    fwrite(zero->data, 1, 17, stdout);
    av_buffer_unref(&zero);
    input = av_malloc(5);
    struct Finalizer readonly = {0};
    a = av_buffer_create(input, 5, observe_release, &readonly, AV_BUFFER_FLAG_READONLY);
    assert(a && !av_buffer_is_writable(a));
    av_buffer_unref(&a);
    assert(readonly.called == 1);
}

struct Pool {
    AVBufferPool *pool;
    atomic_uint allocations, releases, finished;
};

static void release_data(void *opaque, uint8_t *data)
{
    struct Pool *p = opaque;
    atomic_fetch_add(&p->releases, 1);
    av_free(data);
}

static AVBufferRef *allocate(void *opaque, size_t bytes)
{
    struct Pool *p = opaque;
    uint8_t *data = av_malloc(bytes);
    if (!data) return NULL;
    AVBufferRef *r = av_buffer_create(data, bytes, release_data, p, 0);
    if (!r) av_free(data);
    else atomic_fetch_add(&p->allocations, 1);
    return r;
}

static void finish(void *opaque)
{
    struct Pool *p = opaque;
    assert(!p->pool && atomic_load(&p->releases) == atomic_load(&p->allocations));
    atomic_fetch_add(&p->finished, 1);
}

#if HAVE_PTHREADS
static void *borrow(void *opaque)
{
    struct Pool *p = opaque;
    for (unsigned i = 0; i < 100; i++) {
        AVBufferRef *r = av_buffer_pool_get(p->pool);
        assert(r && av_buffer_is_writable(r) && av_buffer_pool_buffer_get_opaque(r) == p);
        memset(r->data, (int)i, r->size);
        AVBufferRef *copy = av_buffer_ref(r);
        assert(copy && !av_buffer_is_writable(r));
        av_buffer_unref(&copy);
        av_buffer_unref(&r);
    }
    return NULL;
}
#endif

static void pools(void)
{
    struct Pool p = {0};
    p.pool = av_buffer_pool_init2(31, &p, allocate, finish);
    assert(p.pool);
    av_max_alloc(1);
    assert(!av_buffer_pool_get(p.pool));
    av_max_alloc(INT_MAX);
    AVBufferRef *a = av_buffer_pool_get(p.pool), *b = av_buffer_pool_get(p.pool);
    assert(a && b && a->data != b->data);
    uint8_t *address = a->data;
    av_buffer_unref(&a);
    a = av_buffer_pool_get(p.pool);
    assert(a && a->data == address && av_buffer_pool_buffer_get_opaque(a) == &p);
    av_buffer_unref(&a);
#if HAVE_PTHREADS
    pthread_t workers[4];
    for (int i = 0; i < 4; i++) assert(!pthread_create(&workers[i], NULL, borrow, &p));
    for (int i = 0; i < 4; i++) assert(!pthread_join(workers[i], NULL));
#endif
    av_buffer_pool_uninit(&p.pool);
    assert(!p.pool && !atomic_load(&p.finished));
    assert(atomic_load(&p.releases) + 1 == atomic_load(&p.allocations));
    av_buffer_unref(&b);
    assert(atomic_load(&p.finished) == 1);
    AVBufferPool *plain = av_buffer_pool_init(13, NULL);
    assert(plain && (a = av_buffer_pool_get(plain)) && a->size == 13);
    av_buffer_pool_uninit(&plain);
    av_buffer_unref(&a);
}

int main(void)
{
    buffers();
    pools();
    puts("buffer references, finalizers and pool lifetime matched");
    return ferror(stdout);
}
