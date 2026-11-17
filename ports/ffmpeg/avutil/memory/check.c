/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "config.h"
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/mem.h"

static void word(uint64_t v) { fwrite(&v, sizeof(v), 1, stdout); }

static void sizes(void)
{
    const size_t cases[] = {0, 1, 2, 7, UINT_MAX, SIZE_MAX / 13, SIZE_MAX / 13 + 1, SIZE_MAX};
    for (size_t i = 0; i < sizeof(cases) / sizeof(*cases); i++)
        for (size_t j = 0; j < sizeof(cases) / sizeof(*cases); j++) {
            size_t result = 0xa5a5;
            word(av_size_mult(cases[i], cases[j], &result));
            word(result);
        }
    const size_t caps[] = {0, 1, 11, 64, 1024};
    const size_t wanted[] = {0, 1, 2, 9, 11, 12, 63, 64, 65, 513};
    for (unsigned i = 0; i < sizeof(caps) / sizeof(*caps); i++) {
        av_max_alloc(caps[i]);
        for (unsigned j = 0; j < sizeof(wanted) / sizeof(*wanted); j++) {
            size_t n = wanted[j];
            void *p = av_malloc_array(1, n), *q = av_calloc(n, 1), *r = av_realloc(NULL, n);
            word(!!p | (!!q << 1) | (!!r << 2));
            if (q) for (size_t k = 0; k < n; k++) assert(((uint8_t *)q)[k] == 0);
#if CONFIG_MEMORY_POISONING
            if (p) for (size_t k = 0; k < n; k++) assert(((uint8_t *)p)[k] == 0x2a);
            if (r) for (size_t k = 0; k < n; k++) assert(((uint8_t *)r)[k] == 0x2a);
#endif
            av_freep(&p); av_free(q); av_free(r); assert(!p);
        }
    }
    av_max_alloc(INT_MAX);
}

static void update(void)
{
    uint8_t *p = av_malloc(12);
    assert(p); memset(p, 0xab, 12);
    assert(!av_reallocp(&p, 31) && p[11] == 0xab);
    assert(!av_reallocp_array(&p, 7, 8) && p[11] == 0xab);
    av_max_alloc(16);
    assert(!av_realloc_array(p, SIZE_MAX, 3));
    assert(!av_realloc(p, 20) && p[11] == 0xab);
    assert(av_reallocp(&p, 20) == AVERROR(ENOMEM) && !p);
    p = av_malloc(9);
    assert(av_reallocp_array(&p, SIZE_MAX, 2) == AVERROR(ENOMEM) && !p);
    p = av_malloc(9);
    assert(!av_realloc_f(p, SIZE_MAX, 2));
    p = NULL;
    assert(!av_reallocp_array(&p, 0, 3));
    av_freep(&p);
    p = av_malloc(3); assert(!av_reallocp(&p, 0) && !p);
    av_max_alloc(INT_MAX);
}

static void duplicate(void)
{
    uint8_t source[16];
    for (unsigned i = 0; i < sizeof(source); i++) source[i] = i + 1;
    source[9] = 0;
    for (size_t count = 0; count <= sizeof(source); count++) {
        char *s = av_strndup((char *)source, count);
        uint8_t *b = av_memdup(source, count);
        assert(s && b); fwrite(s, 1, strlen(s) + 1, stdout); fwrite(b, 1, count, stdout);
        av_free(s); av_free(b);
    }
    char *full = av_strdup((char *)source);
    assert(full && !strcmp(full,(char *)source)); av_free(full);
    assert(!av_strdup(NULL) && !av_strndup(NULL, SIZE_MAX) && !av_memdup(NULL, 0));
    av_max_alloc(9);
    assert(!av_strdup((char *)source) && !av_strndup((char *)source, 10) && !av_memdup(source, 10));
    av_max_alloc(INT_MAX);
}

static void fast_allocations(void)
{
    const size_t limits[] = {1, 32, 64, 1024};
    const size_t sizes[] = {0, 1, 2, 16, 31, 32, 33, 64, 81, 257, 1025, 2, (size_t)UINT_MAX + 1};
    for (unsigned l = 0; l < sizeof(limits) / sizeof(*limits); l++)
        for (int mode = 0; mode < 3; mode++) {
            uint8_t *p = NULL;
            unsigned cap = 0;
            av_max_alloc(limits[l]);
            for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
                size_t need = sizes[i]; unsigned before = cap;
                if (!mode) {
                    uint8_t *old = p;
                    p = av_fast_realloc(old, &cap, need);
                    if (!p) av_free(old);
                } else if (mode == 1) av_fast_malloc(&p, &cap, need);
                else av_fast_mallocz(&p, &cap, need);
                word(cap); word(!!p);
                if (p && before < need && mode == 2)
                    for (unsigned k = 0; k < cap; k++) assert(p[k] == 0);
                if (p && cap) p[cap-1] = 0x61;
            }
            av_free(p);
        }
    av_max_alloc(INT_MAX);
}

static void append(void)
{
    unsigned items[17];
    void **slots = NULL; int n = 0;
    uint8_t *table = NULL; int count = 0;
    for (unsigned i = 0; i < 17; i++) {
        items[i] = i * 113;
        assert(!av_dynarray_add_nofree(&slots, &n, i % 2 ? NULL : &items[i]));
        uint8_t source[3] = { i, i * 13, i ^ 91 };
        uint8_t *item = av_dynarray2_add((void **)&table, &count, 3, i % 2 ? source : NULL);
        assert(item == table + (count - 1) * 3);
        if (!(i % 2)) {
#if CONFIG_MEMORY_POISONING
            assert(item[0] == 0x2a && item[2] == 0x2a);
#endif
            memcpy(item, source, 3);
        }
        for (int j = 0; j < n; j++) assert(slots[j] == (j % 2 ? NULL : &items[j]));
        fwrite(table, 3, count, stdout);
    }
    /* A failure at the next power of two has three different ownership outcomes. */
    while (n < 32) av_dynarray_add(&slots, &n, NULL);
    while (count < 32) assert(av_dynarray2_add((void **)&table, &count, 3, NULL));
    av_max_alloc(1);
    assert(av_dynarray_add_nofree(&slots, &n, NULL) == AVERROR(ENOMEM) && n == 32 && slots);
    av_dynarray_add(&slots, &n, NULL); assert(!slots && !n);
    assert(!av_dynarray2_add((void **)&table, &count, 3, NULL) && !table && !count);
    av_max_alloc(INT_MAX);
}

int main(void)
{
    sizes(); update(); duplicate(); fast_allocations(); append();
    return ferror(stdout);
}
