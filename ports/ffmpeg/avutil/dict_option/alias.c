/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Config {
    const AVClass *class;
    AVDictionary *map;
    AVDictionary **items;
    unsigned count;
    int number;
} Config;

static const AVOptionArrayDef items = {.def = "base=first,base=second", .size_min = 2};
static const AVOption options[] = {
    {"map", NULL, offsetof(Config, map), AV_OPT_TYPE_DICT},
    {"items", NULL, offsetof(Config, items), AV_OPT_TYPE_DICT | AV_OPT_TYPE_FLAG_ARRAY, {.arr = &items}},
    {"number", NULL, offsetof(Config, number), AV_OPT_TYPE_INT, {.i64 = 0}, 0, 10},
    {NULL}
};
static const AVClass cls = {.class_name = "option-alias", .item_name = av_default_item_name,
                            .option = options, .version = LIBAVUTIL_VERSION_INT};

static const char *deny;
char *__real_av_strdup(const char *);
char *__wrap_av_strdup(const char *value)
{
    return deny && !strcmp(deny, value) ? NULL : __real_av_strdup(value);
}

static void show(const AVDictionary *m)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e)))
        printf(" %s=%s", e->key, e->value);
}

static void add(AVDictionary **m, const char *key, const char *value)
{
    assert(!av_dict_set(m, key, value, AV_DICT_MULTIKEY));
}

static void getter(Config *obj, const char *mode)
{
    add(&obj->map, "first", "one");
    add(&obj->map, "second", "two");
    add(&obj->map, "first", "three");
    AVDictionary *out = obj->map;
    const int same = !strcmp(mode, "get-self");
    if (!strcmp(mode, "get-partial"))
        deny = "second";
    if (!strcmp(mode, "get-oom"))
        av_max_alloc(0);
    const int ret = av_opt_get_dict_val(obj, "map", 0, same ? &obj->map : &out);
    deny = NULL;
    av_max_alloc(INT_MAX);
    printf("status=%d same=%d source", ret, out == obj->map);
    show(obj->map);
    printf(" out");
    show(same ? obj->map : out);
    putchar('\n');
    if (!same)
        av_dict_free(&out);
}

static void array(Config *obj, const char *mode)
{
    if (!strcmp(mode, "array-self-copy")) {
        int ret = av_opt_copy(obj, obj);
        printf("status=%d count=%u", ret, obj->count);
        for (unsigned i = 0; i < obj->count; i++)
            show(obj->items[i]);
        putchar('\n');
        return;
    }

    const unsigned index = !strcmp(mode, "array-borrow-last");
    AVDictionary **cell = &obj->items[index];
    av_dict_free(cell);
    add(cell, "number", "2");
    if (strcmp(mode, "array-unrelated")) {
        const char *text = !strcmp(mode, "array-invalid") ? "good=yes,bad" :
                           !strcmp(mode, "array-min") ? "one=only" : "one=new,two=next";
        add(cell, "items", text);
    }
    add(cell, "keep", "left");
    add(cell, "keep", "right");
    add(cell, "number", !strcmp(mode, "array-later-error") ? "bad" : "4");
    const int local = !strcmp(mode, "array-inside") || !strcmp(mode, "array-unrelated");
    AVDictionary *input = *cell;
    const uintptr_t initial = (uintptr_t)input;
    if (!strcmp(mode, "array-copy-failure"))
        deny = "keep";
    int ret = av_opt_set_dict2(obj, local ? cell : &input, 0);
    deny = NULL;
    AVDictionary *result = local ? *cell : input;
    printf("status=%d original=%d number=%d count=%u input", ret, initial == (uintptr_t)result,
           obj->number, obj->count);
    show(result);
    for (unsigned i = 0; i < obj->count; i++) {
        printf(" item%u", i);
        show(obj->items[i]);
    }
    putchar('\n');
    if (!local)
        av_dict_free(&input);
}

/* The ordinary array API takes copies from user maps, strings or its own
 * existing elements. Each fresh object is read back through av_opt_get_array. */
static void typed_array(void)
{
    for (unsigned kind = 0; kind < 4; kind++) {
        for (unsigned replace = 0; replace < 2; replace++) {
            for (unsigned at = 0; at <= 3; at++) {
                for (unsigned n = 1; n <= 2; n++) {
                    for (unsigned fault = 0; fault < 2; fault++) {
                        Config obj = {.class = &cls};
                        av_opt_set_defaults(&obj);
                        AVDictionary *input[2] = {0};
                        const char *strings[] = {"a=first", "broken"};
                        add(&input[0], "a", "first");
                        add(&input[1], "second", "added");
                        const void *value = kind == 0 ? (const void *)input : kind == 1 ? (const void *)strings :
                                            kind == 2 ? (const void *)obj.items : NULL;
                        int type = kind == 1 ? AV_OPT_TYPE_STRING : AV_OPT_TYPE_DICT;
                        deny = fault ? "second" : NULL;
                        int set = av_opt_set_array(&obj, "items", replace ? AV_OPT_ARRAY_REPLACE : 0,
                                                   at, n, type, value);
                        deny = NULL;
                        unsigned length = 0;
                        assert(!av_opt_get_array_size(&obj, "items", 0, &length) && length <= 4);
                        AVDictionary *out[4] = {0};
                        int get = av_opt_get_array(&obj, "items", 0, 0, length, AV_OPT_TYPE_DICT, out);
                        printf("array %u %u %u %u %u set=%d get=%d count=%u", kind, replace, at, n,
                               fault, set, get, length);
                        for (unsigned i = 0; i < length; i++) {
                            printf(" [%u]", i);
                            show(out[i]);
                            av_dict_free(&out[i]);
                        }
                        fputs(" source", stdout);
                        show(input[0]);
                        show(input[1]);
                        putchar('\n');
                        av_dict_free(&input[0]);
                        av_dict_free(&input[1]);
                        av_opt_free(&obj);
                    }
                }
            }
        }
    }
}

int main(int argc, char **argv)
{
    assert(argc == 2);
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "typed-array")) {
        typed_array();
        return 0;
    }
    Config obj = {.class = &cls};
    av_opt_set_defaults(&obj);
    assert(obj.count == 2);
    if (!strncmp(argv[1], "get-", 4))
        getter(&obj, argv[1]);
    else
        array(&obj, argv[1]);
    fflush(stdout);
    av_opt_free(&obj);
    return 0;
}
