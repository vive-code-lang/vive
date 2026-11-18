/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Child {
    const AVClass *class;
    AVDictionary *tags;
} Child;

typedef struct Context {
    const AVClass *class;
    Child child;
    AVDictionary *values, *readonly;
    int number;
    AVDictionary **array;
    unsigned length;
} Context;

static const AVOption child_options[] = {
    {"submap", NULL, offsetof(Child, tags), AV_OPT_TYPE_DICT, {.str = "nested=yes"}},
    {NULL}
};
static const AVClass child_class = {.class_name = "map-child", .item_name = av_default_item_name,
                                    .option = child_options, .version = LIBAVUTIL_VERSION_INT};
static void *child_next(void *obj, void *prev) { return prev ? NULL : &((Context *)obj)->child; }
static const AVOptionArrayDef array_default = {.def = "one=1,second=2"};
static const AVOption options[] = {
    {"values", NULL, offsetof(Context, values), AV_OPT_TYPE_DICT, {.str = "A=1:b=2"}},
    {"readonly", NULL, offsetof(Context, readonly), AV_OPT_TYPE_DICT, {.str = "fixed=yes"}, .flags = AV_OPT_FLAG_READONLY},
    {"number", NULL, offsetof(Context, number), AV_OPT_TYPE_INT, {.i64 = 2}, 0, 10},
    {"array", NULL, offsetof(Context, array), AV_OPT_TYPE_DICT | AV_OPT_TYPE_FLAG_ARRAY, {.arr = &array_default}},
    {NULL}
};
static const AVClass cls = {.class_name = "map-options", .item_name = av_default_item_name,
                            .option = options, .child_next = child_next, .version = LIBAVUTIL_VERSION_INT};

static const char *deny;
static unsigned denied;
char *__real_av_strdup(const char *);
char *__wrap_av_strdup(const char *str)
{
    if (deny && !strcmp(str, deny)) {
        denied++;
        return NULL;
    }
    return __real_av_strdup(str);
}

static void start(Context *o)
{
    *o = (Context){.class = &cls, .child.class = &child_class};
    av_opt_set_defaults(o);
    av_opt_set_defaults(&o->child);
}

static void stop(Context *o)
{
    av_opt_free(&o->child);
    av_opt_free(o);
    assert(!o->values && !o->readonly && !o->array && !o->length && !o->child.tags);
}

static void show(const AVDictionary *m)
{
    printf(" %d", av_dict_count(m));
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e)))
        printf(" [%s]=[%s]", e->key, e->value);
}

static void print_option(Context *o, const char *name, int flags)
{
    uint8_t *text = NULL;
    int ret = av_opt_get(o, name, flags, &text);
    printf(" get %d %d %s default %d\n", ret, text != NULL, text ? (const char*)text : "-",
           av_opt_is_set_to_default_by_name(o, name, flags));
    av_free(text);
}

static void strings(void)
{
    const char *names[] = {"values", "readonly", "submap", "number", "array", "absent"};
    const char *texts[] = {NULL, "", "A=1:b=2", "b=2:A=1", "a=1:b=2", "a=x:A=y", "k=v:",
            "literal\\=key='quoted:value':next=done", "a=x:broken", "missing=", "=value",
            "one=1,two=2", "k=1:k=1", "2", "20", "A=9:b=2", "A=1:b=9", "a=b:two='partial:tail", "unicode=\xc3\xa9"};
    for (unsigned n = 0; n < sizeof(names) / sizeof(*names); n++) {
        for (unsigned i = 0; i < sizeof(texts) / sizeof(*texts); i++) {
            for (int flags = 0; flags < 8; flags++) {
                if (flags & AV_OPT_SEARCH_FAKE_OBJ)
                    continue;
                Context o;
                start(&o);
                int ret = av_opt_set(&o, names[n], texts[i], flags);
                printf("string %u %u %d %d", n, i, flags, ret);
                print_option(&o, names[n], flags);
                stop(&o);
            }
        }
    }
}

static void copies(void)
{
    const char *names[] = {"values", "readonly", "submap", "number", "absent"};
    for (unsigned n = 0; n < sizeof(names) / sizeof(*names); n++) {
        for (unsigned initial = 0; initial < 3; initial++) {
            for (unsigned fault = 0; fault < 4; fault++) {
                Context o;
                start(&o);
                AVDictionary *src = NULL, *out = NULL;
                if (initial) {
                    assert(!av_dict_set(&src, "first", "1", 0));
                    assert(!av_dict_set(&src, "second", "2", 0));
                }
                if (initial == 2)
                    assert(!av_dict_set(&out, "retained", "yes", 0));
                denied = 0;
                deny = fault == 1 ? "second" : fault == 2 ? "1" : NULL;
                int set = av_opt_set_dict_val(&o, names[n], src, AV_OPT_SEARCH_CHILDREN);
                deny = NULL;
                printf("copy %u %u %u set %d %u", n, initial, fault, set, denied);
                show(src);
                show(o.values);
                show(o.child.tags);
                denied = 0;
                deny = fault == 3 ? "second" : NULL;
                int get = av_opt_get_dict_val(&o, names[n], AV_OPT_SEARCH_CHILDREN, &out);
                deny = NULL;
                printf(" get %d %u", get, denied);
                show(out);
                putchar('\n');
                av_dict_free(&out);
                av_dict_free(&src);
                stop(&o);
            }
        }
    }
}

static void apply(void)
{
    const char *keys[] = {"u", "number", "V", "submap", "u", "values", "number", "ending"};
    const char *values[] = {"left", "4", "keep", "nested=yes", "right", "one=A:two=B", "8", "last"};
    for (unsigned length = 0; length <= 8; length++) {
        for (unsigned broken = 0; broken < 9; broken++) {
            for (unsigned flags = 0; flags <= 1; flags++) {
                Context o;
                start(&o);
                AVDictionary *input = NULL;
                for (unsigned i = 0; i < length; i++)
                    assert(!av_dict_set(&input, keys[i], i == broken ? "bad" : values[i], AV_DICT_MULTIKEY));
                const AVDictionary *before = input;
                int ret = av_opt_set_dict2(&o, &input, flags);
                printf("apply %u %u %u status %d same %d number %d", length, broken, flags,
                       ret, before == input, o.number);
                show(input);
                show(o.values);
                show(o.child.tags);
                putchar('\n');
                av_dict_free(&input);
                stop(&o);
            }
        }
    }
    Context o;
    start(&o);
    AVDictionary *input = NULL;
    assert(!av_dict_set(&input, "number", "6", 0));
    assert(!av_dict_set(&input, "keep", "value", 0));
    assert(!av_dict_set(&input, "denied", "last", 0));
    deny = "denied";
    denied = 0;
    const AVDictionary *before = input;
    int ret = av_opt_set_dict(&o, &input);
    deny = NULL;
    printf("leftover-oom %d %u %d %d", ret, denied, before == input, o.number);
    show(input);
    putchar('\n');
    assert(!av_opt_set_dict2(&o, NULL, 0));
    av_dict_free(&input);
    stop(&o);
}

static void object_copy(void)
{
    for (unsigned shallow = 0; shallow < 2; shallow++) {
        for (unsigned fault = 0; fault < 3; fault++) {
            Context src, dst;
            start(&src);
            assert(!av_opt_set(&src, "values", "first=1:second=2", 0));
            assert(!av_opt_set(&src, "array", "item=one,second=two,third=three", 0));
            if (shallow) {
                dst = src;
                /* This child object is separate from its parent's options. */
                dst.child.tags = NULL;
            } else {
                start(&dst);
            }
            denied = 0;
            deny = fault == 1 ? "second" : fault == 2 ? "three" : NULL;
            int ret = av_opt_copy(&dst, &src);
            deny = NULL;
            printf("object-copy %u %u %d %u maps-alias %d array-alias %d %u %u", shallow, fault,
                   ret, denied, dst.values == src.values, dst.array == src.array, dst.length, src.length);
            show(dst.values);
            show(src.values);
            for (unsigned i = 0; i < dst.length; i++)
                show(dst.array[i]);
            putchar('\n');
            stop(&dst);
            stop(&src);
        }
    }
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    strings();
    copies();
    apply();
    object_copy();
    return 0;
}
