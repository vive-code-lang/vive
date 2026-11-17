/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "config.h"
#include <assert.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if HAVE_PTHREADS
#include <pthread.h>
#endif
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

struct ObjectObserver { void **slot; void *other; unsigned calls; };
static void release_object(AVRefStructOpaque opaque, void *obj)
{
    struct ObjectObserver *o = opaque.nc;
    assert(!*o->slot && av_refstruct_exclusive(o->other));
    assert(((uint8_t *)obj)[3] == 91);
    o->calls++;
}

static void references(void)
{
    uint8_t *b = av_refstruct_allocz(31);
    assert(b && av_refstruct_exclusive(b));
    for (unsigned i = 0; i < 31; i++) assert(!b[i]);
    struct ObjectObserver o = {0};
    void *a = av_refstruct_alloc_ext(17, AV_REFSTRUCT_FLAG_NO_ZEROING, &o, release_object);
    assert(a); o.slot = &a; o.other = b;
    ((uint8_t *)a)[3] = 91;
    const void *t = av_refstruct_ref_c(a);
    assert(t == a && !av_refstruct_exclusive(a));
    av_refstruct_unref(&t);
    assert(!t && av_refstruct_exclusive(a));
    av_refstruct_replace(&a, a);
    assert(!o.calls && av_refstruct_exclusive(a));
    av_refstruct_replace(&a, b);
    assert(o.calls == 1 && a == b && !av_refstruct_exclusive(b));
    av_refstruct_replace(&a, NULL);
    assert(!a && av_refstruct_exclusive(b));
    a = av_refstruct_ref(b);
    assert(a == b);
    av_refstruct_unref(&b);
    av_refstruct_unref(&a);
    av_refstruct_unref(&a);
    assert(!av_refstruct_allocz(SIZE_MAX));
}

struct Context { AVRefStructPool *pool; int fail, nested, initialized, resets, frees, finished; };
static int initialize(AVRefStructOpaque opaque, void *obj)
{
    struct Context *c = opaque.nc;
    c->initialized++;
    putchar('I');
    if (c->nested == 1) {
        c->nested = 2;
        void *other = av_refstruct_pool_get(c->pool);
        assert(other && other != obj);
        av_refstruct_unref(&other);
    }
    memset(obj, 0x35, 19);
    return c->fail ? AVERROR(EINVAL) : 0;
}
static void reset_entry(AVRefStructOpaque opaque, void *obj)
{
    struct Context *c = opaque.nc;
    c->resets++;
    putchar('R'); putchar(((uint8_t *)obj)[0]);
    memset(obj, 0x52, 19);
}
static void free_entry(AVRefStructOpaque opaque, void *obj)
{
    struct Context *c = opaque.nc;
    c->frees++;
    putchar('F'); putchar(((uint8_t *)obj)[0]);
}
static void finished(AVRefStructOpaque opaque)
{
    struct Context *c = opaque.nc;
    assert(!c->pool);
    c->finished++; putchar('P');
}

static void modes(void)
{
    for (unsigned f = 0; f < 16; f++) for (unsigned callbacks = 0; callbacks < 4; callbacks++) {
        const unsigned always = AV_REFSTRUCT_POOL_FLAG_ZERO_EVERY_TIME;
        unsigned flags = ((f & 1) ? AV_REFSTRUCT_POOL_FLAG_NO_ZEROING : 0) |
                         ((f & 2) ? AV_REFSTRUCT_POOL_FLAG_RESET_ON_INIT_ERROR : 0) |
                         ((f & 4) ? AV_REFSTRUCT_POOL_FLAG_FREE_ON_INIT_ERROR : 0) |
                         ((f & 8) ? always : 0);
        struct Context c = {0};
        c.pool = av_refstruct_pool_alloc_ext(19, flags, &c, initialize, callbacks & 1 ? reset_entry : NULL,
                                              callbacks & 2 ? free_entry : NULL, finished);
        assert(c.pool);
        c.fail = 1;
        assert(!av_refstruct_pool_get(c.pool));
        assert(c.initialized == 1 && c.resets == !!((f & 2) && (callbacks & 1)) &&
               c.frees == !!((f & 4) && (callbacks & 2)));
        c.fail = 0; c.nested = 1;
        uint8_t *a = av_refstruct_pool_get(c.pool);
        assert(a && c.initialized == 3 && c.nested == 2);
        for (unsigned i = 0; i < 19; i++) assert(a[i] == (flags & always ? 0 : 0x35));
        memset(a, 0x62, 19);
        uint8_t *address = a;
        av_refstruct_unref(&a);
        a = av_refstruct_pool_get(c.pool);
        assert(a == address && c.initialized == 3);
        uint8_t expected = flags & always ? 0 : callbacks & 1 ? 0x52 : 0x62;
        for (unsigned i = 0; i < 19; i++) assert(a[i] == expected);
        av_refstruct_pool_uninit(&c.pool);
        assert(!c.pool && !c.finished);
        av_refstruct_unref(&a);
        assert(c.finished == 1);
        putchar('\n');
    }
}

#if HAVE_PTHREADS
static void *borrow(void *opaque)
{
    AVRefStructPool *pool = opaque;
    for (unsigned k = 0; k < 120; k++) {
        uint8_t *b = av_refstruct_pool_get(pool);
        assert(b && av_refstruct_exclusive(b));
        for (unsigned i = 0; i < 29; i++) assert(!b[i]);
        memset(b, 0xa5, 29);
        uint8_t *copy = av_refstruct_ref(b);
        assert(!av_refstruct_exclusive(copy));
        av_refstruct_unref(&copy); av_refstruct_unref(&b);
    }
    return NULL;
}
#endif
int main(void)
{
    references(); modes();
    av_max_alloc(1);
    assert(!av_refstruct_pool_alloc(19, 0) && !av_refstruct_allocz(19));
    av_max_alloc(INT_MAX);
    AVRefStructPool *pool = av_refstruct_pool_alloc(29, AV_REFSTRUCT_POOL_FLAG_ZERO_EVERY_TIME);
    assert(pool);
#if HAVE_PTHREADS
    pthread_t workers[4];
    for (int i = 0; i < 4; i++) assert(!pthread_create(&workers[i], NULL, borrow, pool));
    for (int i = 0; i < 4; i++) assert(!pthread_join(workers[i], NULL));
#endif
    av_refstruct_pool_uninit(&pool);
    return ferror(stdout);
}
