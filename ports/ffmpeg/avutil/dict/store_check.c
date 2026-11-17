/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum Failure { NONE, DUP, CREATE, ARRAY, APPEND };
static enum Failure failure;
static int fail_at, calls, active;
static uintptr_t watched[2];
static char released[8];
static int releases;

static int reject(enum Failure site)
{
    return active && failure == site && ++calls == fail_at;
}

char *__real_av_strdup(const char *);
char *__wrap_av_strdup(const char *s)
{
    return reject(DUP) ? NULL : __real_av_strdup(s);
}
void *__real_av_mallocz(size_t);
void *__wrap_av_mallocz(size_t size)
{
    return reject(CREATE) ? NULL : __real_av_mallocz(size);
}
void *__real_av_realloc_array(void *, size_t, size_t);
void *__wrap_av_realloc_array(void *p, size_t n, size_t s)
{
    return reject(ARRAY) ? NULL : __real_av_realloc_array(p, n, s);
}
void *__real_av_realloc(void *, size_t);
void *__wrap_av_realloc(void *p, size_t size)
{
    return reject(APPEND) ? NULL : __real_av_realloc(p, size);
}
void __real_free(void *);
void __wrap_free(void *p)
{
    if (active && p) {
        for (int i = 0; i != 2; i++) {
            if ((uintptr_t)p == watched[i]) {
                watched[i] = 0;
                released[releases++] = i ? 'v' : 'k';
                released[releases] = 0;
            }
        }
    }
    __real_free(p);
}

static void snapshot(const AVDictionary *m)
{
    printf(" %d %d", !!m, av_dict_count(m));
    const AVDictionaryEntry *entry = NULL;
    while ((entry = av_dict_iterate(m, entry)))
        printf(" %s=%s", entry->key, entry->value);
}

static void seed(AVDictionary **m)
{
    assert(!av_dict_set(m, "artist", "A", AV_DICT_MULTIKEY));
    assert(!av_dict_set(m, "ARTIST", "B", AV_DICT_MULTIKEY));
    assert(!av_dict_set(m, "artist-side", "C", AV_DICT_MULTIKEY));
    assert(!av_dict_set(m, "track", "one", 0));
}

static void change(int flags, int mode, enum Failure at, int index)
{
    static const char *const keys[] = {"artist", "ART", "artist", "missing", NULL, "artist", "comment", "artist"};
    static const char *const values[] = {"X", "X", NULL, NULL, "owned", "A", "", ""};
    AVDictionary *m = NULL;
    if (mode < 6)
        seed(&m);
    char *key = keys[mode] ? av_strdup(keys[mode]) : NULL;
    char *value = values[mode] ? av_strdup(values[mode]) : NULL;
    uintptr_t saved_key = (uintptr_t)key, saved_value = (uintptr_t)value;
    watched[0] = saved_key;
    watched[1] = saved_value;
    failure = at;
    fail_at = index;
    calls = releases = 0;
    released[0] = 0;
    active = 1;
    int ret = av_dict_set(&m, key, value, flags);
    printf("set %d %d %d %d %d %s", flags, mode, at, index, ret, released);
    snapshot(m);
    unsigned same_key = 0, same_value = 0;
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e))) {
        same_key += (uintptr_t)e->key == saved_key;
        same_value += (uintptr_t)e->value == saved_value;
    }
    printf(" %u %u", same_key, same_value);
    failure = NONE;
    av_dict_free(&m);
    assert(!m);
    printf(" %s\n", released);
    if (saved_key && (flags & AV_DICT_DONT_STRDUP_KEY))
        assert(!watched[0]);
    if (saved_value && (flags & AV_DICT_DONT_STRDUP_VAL))
        assert(!watched[1]);
    active = 0;
    if (!(flags & AV_DICT_DONT_STRDUP_KEY))
        av_free(key);
    if (!(flags & AV_DICT_DONT_STRDUP_VAL))
        av_free(value);
}

static void copy_prefix(enum Failure site, int n)
{
    AVDictionary *src = NULL, *dst = NULL;
    assert(!av_dict_set(&src, "first", "left", 0));
    assert(!av_dict_set(&src, "second", "right", 0));
    assert(!av_dict_set(&dst, "preexisting", "retained", 0));
    failure = site;
    fail_at = n;
    calls = 0;
    active = 1;
    int ret = av_dict_copy(&dst, src, 0);
    active = 0;
    printf("copy-prefix %d %d %d", site, n, ret);
    snapshot(src);
    snapshot(dst);
    putchar('\n');
    av_dict_free(&dst);
    av_dict_free(&src);
}

int main(void)
{
    for (int flags = 0; flags != 256; flags++)
        for (int op = 0; op != 8; op++)
            change(flags, op, NONE, 0);
    static const int flags[] = {0, 4, 8, 12, 16, 32, 64, 128, 192, 255};
    for (unsigned i = 0; i < sizeof(flags) / sizeof(*flags); i++)
        for (int op = 0; op != 8; op++)
            for (int site = DUP; site <= APPEND; site++)
                for (int n = 1; n <= 2; n++)
                    change(flags[i], op, site, n);
    for (int site = DUP; site <= APPEND; site++)
        for (int n = 1; n <= 5; n++)
            copy_prefix(site, n);
    return 0;
}
