/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/opt.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Context {
    const AVClass *class;
    AVDictionary *values;
    int number;
} Context;

static const AVOption opts[] = {
    {"values", NULL, offsetof(Context, values), AV_OPT_TYPE_DICT},
    {"number", NULL, offsetof(Context, number), AV_OPT_TYPE_INT, {.i64 = 0}, 0, 10},
    {NULL}
};
static const AVClass cls = {.class_name = "owned-map", .item_name = av_default_item_name,
                            .option = opts, .version = LIBAVUTIL_VERSION_INT};

static void fields(const AVDictionary *m)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e)))
        printf(" %s=%s", e->key, e->value);
}

int main(int argc, char **argv)
{
    assert(argc == 2);
    Context obj = {.class = &cls};
    int ret;
    if (!strcmp(argv[1], "set-same") || !strcmp(argv[1], "set-same-oom")) {
        assert(!av_dict_set(&obj.values, "one", "1", 0));
        AVDictionary *source = obj.values;
        int limited = !strcmp(argv[1], "set-same-oom");
        if (limited)
            av_max_alloc(0);
        ret = av_opt_set_dict_val(&obj, "values", source, 0);
        av_max_alloc(INT_MAX);
        assert(ret == (limited ? AVERROR(ENOMEM) : 0) && source != obj.values);
        printf("%s status=%d independent=%d source", argv[1], ret, source != obj.values);
        fields(source);
        fputs(" destination", stdout);
        fields(obj.values);
        putchar('\n');
        av_dict_free(&source);
    } else if (!strcmp(argv[1], "copy-self")) {
        assert(!av_dict_set(&obj.values, "one", "1", 0));
        AVDictionary *source = obj.values;
        ret = av_opt_copy(&obj, &obj);
        printf("copy-self status=%d retained=%d", ret, source == obj.values);
        fields(obj.values);
        putchar('\n');
    } else {
        const char *first = !strcmp(argv[1], "apply-bad-first") ? "broken" : "new=one";
        assert(!av_dict_set(&obj.values, "values", first, 0));
        assert(!av_dict_set(&obj.values, "number", "4", 0));
        assert(!av_dict_set(&obj.values, "unknown", "held", 0));
        if (!strcmp(argv[1], "apply-failure"))
            assert(!av_dict_set(&obj.values, "number", "bad", AV_DICT_MULTIKEY));
        AVDictionary *before = obj.values;
        ret = av_opt_set_dict2(&obj, &obj.values, 0);
        printf("apply status=%d number=%d original=%d", ret, obj.number, obj.values == before);
        fields(obj.values);
        putchar('\n');
    }
    fflush(stdout);
    av_opt_free(&obj);
    return 0;
}
