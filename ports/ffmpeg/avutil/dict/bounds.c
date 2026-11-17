/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include "libavutil/dict.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct Page { char *base; size_t size; };

static struct Page page(void)
{
    size_t size = sysconf(_SC_PAGESIZE);
    char *base = mmap(NULL, size * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED && !mprotect(base + size, size, PROT_NONE));
    return (struct Page){base, size};
}

static char *suffix(struct Page p, size_t n)
{
    char *s = p.base + p.size - n - 1;
    memset(s, 'a', n);
    s[n] = 0;
    return s;
}

/* Give the real setter a strdup allocation that ends at a guard page.
 * Track its ordinary release without modifying entries returned by FFmpeg. */
static const char *select_key;
static char *bounded_key;
char *__real_av_strdup(const char *);
char *__wrap_av_strdup(const char *s)
{
    return s == select_key ? bounded_key : __real_av_strdup(s);
}

void __real_free(void *);
void __wrap_free(void *p)
{
    if (p && p == bounded_key) {
        bounded_key = NULL;
        return;
    }
    __real_free(p);
}

int main(void)
{
    const size_t sizes[] = {0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 63, 127, 255, 511, 2047};
    struct Page text = page(), query = page();
    AVDictionary *m = NULL;
    char name[2048];
    memset(name, 'a', sizeof(name));
    unsigned calls = 0;
    for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
        size_t n = sizes[i];
        name[n] = 0;
        bounded_key = suffix(text, n);
        select_key = name;
        assert(!av_dict_set(&m, name, "value", 0));
        select_key = NULL;
        name[n] = 'a';
        const AVDictionaryEntry *e = av_dict_iterate(m, NULL);
        assert(e && e->key == bounded_key);
        for (unsigned j = 0; j < sizeof(sizes) / sizeof(*sizes); j++) {
            size_t k = sizes[j];
            char *key = suffix(query, k);
            for (int difference = 0; difference < 3; difference++) {
                if (k)
                    key[k - 1] = difference == 1 ? 'A' : difference == 2 ? (char)0xff : 'a';
                for (int flag = 0; flag < 4; flag++) {
                    int length = n == k || ((flag & AV_DICT_IGNORE_SUFFIX) && k <= n);
                    int same = !k || !difference || (difference == 1 && !(flag & AV_DICT_MATCH_CASE));
                    assert(av_dict_get(m, key, NULL, flag) == (same && length ? e : NULL));
                    calls++;
                }
            }
        }
        av_dict_free(&m);
        assert(!bounded_key);
    }
    assert(!munmap(text.base, text.size * 2) && !munmap(query.base, query.size * 2));
    printf("%u bounded public lookups\n", calls);
    return 0;
}
