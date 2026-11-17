/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avstring.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <stddef.h>
#include <stdio.h>

typedef struct Options {
    const AVClass *class;
    int level;
    char *label;
    AVDictionary *tags;
} Options;

static const AVOption fields[] = {
    {"level", NULL, offsetof(Options, level), AV_OPT_TYPE_INT, {.i64 = 2}, 0, 9},
    {"label", NULL, offsetof(Options, label), AV_OPT_TYPE_STRING, {.str = "seed"}},
    {"tags", NULL, offsetof(Options, tags), AV_OPT_TYPE_DICT, {.str = "first=1"}},
    {NULL},
};

static const AVClass cls = {
    .class_name = "options", .item_name = av_default_item_name,
    .option = fields, .version = LIBAVUTIL_VERSION_INT,
};

static void print_dict(const AVDictionary *dict)
{
    const AVDictionaryEntry *it = NULL;
    while ((it = av_dict_iterate(dict, it)))
        printf(" [%s]=[%s]", it->key, it->value);
}

static void split(const char *text, unsigned flags)
{
    const char *at = text;
    char *key = NULL, *value = NULL;
    int ret = av_opt_get_key_value(&at, "=", ":", flags, &key, &value);
    printf("split %u %d %td [%s] [%s]\n", flags, ret, at - text,
           key ? key : "<null>", value ? value : "<null>");
    av_free(key);
    av_free(value);
}

int main(void)
{
    static const char *cases[] = {"level=4", "8:hello", "label='quoted:value':level=3",
        "tags=ab\\=3", "tags=x=1", "level=5:absent=x", "", " : ", "'x=y'", "level=200"};
    static const char *shorthand[] = {"level", "label", NULL};
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < sizeof(cases) / sizeof(*cases); i++) {
        split(cases[i], 0);
        split(cases[i], AV_OPT_FLAG_IMPLICIT_KEY);
        for (int legacy = 0; legacy <= 1; legacy++) {
            Options src = {.class = &cls}, dst = {.class = &cls};
            av_opt_set_defaults(&src);
            int ret = legacy ? av_set_options_string(&src, cases[i], "=", ":")
                             : av_opt_set_from_string(&src, cases[i], shorthand, "=", ":");
            printf("set %d %d %d [%s]", legacy, ret, src.level, src.label);
            print_dict(src.tags);
            AVDictionary *input = NULL, *got = NULL, *unknown = NULL;
            av_dict_set(&input, "A", "one", AV_DICT_MULTIKEY);
            av_dict_set(&input, "a", "two", AV_DICT_MULTIKEY);
            printf(" replace %d", av_opt_set_dict_val(&src, "tags", input, 0));
            av_dict_free(&input);
            printf(" copy %d", av_opt_copy(&dst, &src));
            av_dict_set(&src.tags, "A", "changed", 0);
            printf(" get %d", av_opt_get_dict_val(&dst, "tags", 0, &got));
            print_dict(got);
            av_dict_free(&got);
            av_dict_set(&unknown, "missing", "retained", 0);
            av_dict_set(&unknown, "level", "4", 0);
            printf(" apply %d", av_opt_set_dict2(&dst, &unknown, 0));
            print_dict(unknown);
            av_dict_free(&unknown);
            char *text = NULL;
            for (int mode = 0; mode <= 1; mode++) {
                int s = av_opt_serialize(&dst, 0, mode ? AV_OPT_SERIALIZE_SKIP_DEFAULTS : 0,
                                         &text, '=', ':');
                printf(" serialize %d [%s]", s, text ? text : "<null>");
                av_freep(&text);
            }
            putchar('\n');
            av_opt_free(&dst);
            av_opt_free(&src);
        }
    }
    return 0;
}
