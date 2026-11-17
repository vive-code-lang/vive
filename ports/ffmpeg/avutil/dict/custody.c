/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned array_count, moves, denied;
static size_t denied_size;
static void *skip_cleanup[2];

void __real_free(void *);
void __wrap_free(void *p)
{
    for (int i = 0; p && i < 2; i++) {
        if (skip_cleanup[i] == p) {
            skip_cleanup[i] = NULL;
            return;
        }
    }
    __real_free(p);
}

void *__real_av_malloc(size_t);
void *__wrap_av_malloc(size_t size)
{
    if (denied_size && size == denied_size) {
        denied++;
        return NULL;
    }
    return __real_av_malloc(size);
}
void *__real_av_realloc_array(void *, size_t, size_t);
void *__wrap_av_realloc_array(void *old, size_t count, size_t width)
{
    if (array_count && old) {
        if (++moves > 3)
            return NULL;
        void *next = av_malloc_array(count, width);
        assert(next);
        memcpy(next, old, array_count * width);
        av_free(old);
        array_count = count;
        return next;
    }
    return __real_av_realloc_array(old, count, width);
}

static void shared(int flags)
{
    AVDictionary *src = NULL, *dst = NULL;
    int ret;
    if (!flags) {
        char *one = av_strdup("shared");
        assert(one);
        ret = av_dict_set(&dst, one, one, AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
        assert(!ret && !strcmp(dst ? av_dict_get(dst, "shared", NULL, 0)->value : "", "shared"));
    } else {
        assert(!av_dict_set(&src, "k", "v", 0));
        ret = av_dict_copy(&dst, src, flags);
        assert(!ret && !strcmp(av_dict_get(dst, "k", NULL, 0)->value, "v"));
    }
    const AVDictionaryEntry *d = av_dict_iterate(dst, NULL), *s = av_dict_iterate(src, NULL);
    printf("shared %d key-alias %d value-alias %d\n", flags, s ? s->key == d->key : d->key == d->value,
           s ? s->value == d->value : d->key == d->value);
    fflush(stdout);
    av_dict_free(&src);
    av_dict_free(&dst);
}

static void self_copy(void)
{
    AVDictionary *m = NULL;
    assert(!av_dict_set(&m, "a", "1", 0) && !av_dict_set(&m, "b", "2", 0));
    array_count = 2;
    int ret = av_dict_copy(&m, m, AV_DICT_MULTIKEY);
    printf("self %d %d %u", ret, av_dict_count(m), moves);
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e)))
        printf(" %s=%s", e->key, e->value);
    putchar('\n');
    av_dict_free(&m);
}

static void aliased_parse(int which, int large)
{
    AVDictionary *m = NULL;
    char input[600] = "h=one:second=two", sep[600];
    const char *parts[] = {input, "=", ":"};
    if (large && !which) {
        memset(input + strlen(input), 'z', 450);
    } else if (large) {
        sep[0] = which == 1 ? '=' : ':';
        memset(sep + 1, '~', 460);
        sep[461] = 0;
        parts[which] = sep;
    }
    assert(!av_dict_set(&m, "h", parts[which], 0));
    parts[which] = av_dict_get(m, "h", NULL, 0)->value;
    int ret = av_dict_parse_string(&m, parts[0], parts[1], parts[2], 0);
    const AVDictionaryEntry *a = av_dict_get(m, "h", NULL, 0), *b = av_dict_get(m, "second", NULL, 0);
    assert(!ret && a && b && !strcmp(a->value, "one") && !strcmp(b->value, input + strlen("h=one:second=")));
    printf("parse %d %d %d %zu\n", which, large, av_dict_count(m), strlen(b->value));
    av_dict_free(&m);
}

static void snapshot_refusal(int aliased)
{
    AVDictionary *m = NULL;
    char text[600] = "present=changed:second=";
    memset(text + strlen(text), 'v', 480);
    assert(!av_dict_set(&m, "present", aliased ? text : "original", 0));
    const char *src = aliased ? av_dict_get(m, "present", NULL, 0)->value : text;
    denied_size = strlen(src) + 1;
    int ret = av_dict_parse_string(&m, src, "=", ":", 0);
    denied_size = 0;
    if (aliased) {
        assert(ret == -ENOMEM && denied == 1 && av_dict_count(m) == 1);
        assert(!strcmp(av_dict_get(m, "present", NULL, 0)->value, text));
    } else {
        assert(ret == 0 && denied == 0 && av_dict_count(m) == 2);
        assert(!strcmp(av_dict_get(m, "present", NULL, 0)->value, "changed"));
    }
    printf("snapshot %s %d %d %u\n", aliased ? "borrowed" : "disjoint", ret, av_dict_count(m), denied);
    av_dict_free(&m);
}

static void nonalias_cap(void)
{
    AVDictionary *m = NULL;
    char long_input[500], separators[500];
    memset(long_input, 'x', sizeof(long_input) - 1);
    long_input[sizeof(long_input) - 1] = 0;
    memset(separators, '=', sizeof(separators) - 1);
    separators[sizeof(separators) - 1] = 0;
    assert(!av_dict_set(&m, "present", "old", 0));
    av_max_alloc(96);
    int invalid = av_dict_parse_string(&m, long_input, "=", ":", 0);
    int ok = av_dict_parse_string(&m, "present=one:second=two", separators, ":", 0);
    av_max_alloc(INT_MAX);
    assert(invalid == -EINVAL && ok == 0 && av_dict_count(m) == 2);
    printf("disjoint-cap %d %d %d\n", invalid, ok, av_dict_count(m));
    av_dict_free(&m);
}

static void copy_refusal(void)
{
    AVDictionary *src = NULL, *dst = NULL;
    assert(!av_dict_set(&src, "k", "v", 0));
    assert(!av_dict_set(&dst, "k", "old", 0));
    av_max_alloc(0);
    int ret = av_dict_copy(&dst, src, AV_DICT_DONT_STRDUP_KEY | AV_DICT_DONT_STRDUP_VAL);
    av_max_alloc(INT_MAX);
    AVDictionaryEntry *d = av_dict_get(dst, "k", NULL, 0);
    const AVDictionaryEntry *s = av_dict_iterate(src, NULL);
    printf("copy-cap %d %s=%s aliases %d %d\n", ret, d->key, d->value, d->key == s->key, d->value == s->value);
    /* Count the original alias above, then free that allocation exactly once.
     * The independent shared cases exercise unmodified destruction. */
    if (d->key == s->key)
        skip_cleanup[0] = d->key;
    if (d->value == s->value)
        skip_cleanup[1] = d->value;
    av_dict_free(&dst);
    av_dict_free(&src);
}

int main(int argc, char **argv)
{
    assert(argc >= 2);
    if (!strcmp(argv[1], "shared")) shared(atoi(argv[2]));
    else if (!strcmp(argv[1], "copy-cap")) copy_refusal();
    else if (!strcmp(argv[1], "self")) self_copy();
    else if (!strcmp(argv[1], "parse")) aliased_parse(atoi(argv[2]), atoi(argv[3]));
    else if (!strcmp(argv[1], "snapshot")) snapshot_refusal(0);
    else if (!strcmp(argv[1], "snapshot-alias")) snapshot_refusal(1);
    else if (!strcmp(argv[1], "snapshot-cap")) nonalias_cap();
    else return 2;
    return 0;
}
