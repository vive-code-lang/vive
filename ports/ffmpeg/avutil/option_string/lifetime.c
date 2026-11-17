/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* lifetime CASE LEGACY WIDE [raw|detached] [error]
 * Detaching supplies a defined stock oracle when the first assignment
 * releases the storage that contains subsequent parser input. */
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/channel_layout.h"
#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Config {
    const AVClass *class;
    char *text, *other, *keys, *pairs;
    uint8_t *blob;
    int blob_size;
    AVDictionary *map;
    char **names;
    unsigned name_count;
    AVDictionary **maps;
    unsigned map_count;
    AVChannelLayout ch, *layouts;
    unsigned layout_count;
} Config;
static const AVOption opts[]={
    {"text",NULL,offsetof(Config,text),AV_OPT_TYPE_STRING},{"other",NULL,offsetof(Config,other),AV_OPT_TYPE_STRING},
    {"keys",NULL,offsetof(Config,keys),AV_OPT_TYPE_STRING},{"pairs",NULL,offsetof(Config,pairs),AV_OPT_TYPE_STRING},
    {"blob",NULL,offsetof(Config,blob),AV_OPT_TYPE_BINARY},
    {"map",NULL,offsetof(Config,map),AV_OPT_TYPE_DICT},
    {"names",NULL,offsetof(Config,names),AV_OPT_TYPE_STRING | AV_OPT_TYPE_FLAG_ARRAY},
    {"maps",NULL,offsetof(Config,maps),AV_OPT_TYPE_DICT | AV_OPT_TYPE_FLAG_ARRAY},
    {"ch",NULL,offsetof(Config,ch),AV_OPT_TYPE_CHLAYOUT},
    {"layouts",NULL,offsetof(Config,layouts),AV_OPT_TYPE_CHLAYOUT | AV_OPT_TYPE_FLAG_ARRAY},{NULL}};
static const AVClass cls={.class_name="owned-option-source",.item_name=av_default_item_name,.option=opts,.version=LIBAVUTIL_VERSION_INT};

static void report_error(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vprintf(fmt, args);
}

/* Detach the arguments for a stock control while preserving the receiver.
 * The two setters then observe identical option mutations and token history. */
static int set_options(Config *c, int legacy, const char *src, const char *const *names,
                       const char *keys, const char *pairs, int detached)
{
    if (!detached)
        return legacy ? av_set_options_string(c, src, keys, pairs)
                      : av_opt_set_from_string(c, src, names, keys, pairs);
    size_t count = 0;
    while (names && names[count])
        count++;
    char **copies = calloc(count + 1, sizeof(*copies));
    assert(copies);
    /* libc copies keep the control independent of the av_max_alloc setting. */
    size_t n = strlen(src) + strlen(keys) + strlen(pairs) + 3;
    for (size_t i = 0; i < count; i++)
        n += strlen(names[i]) + 1;
    char *s = malloc(n);
    assert(s);
    char *k = s + strlen(strcpy(s, src)) + 1;
    char *p = k + strlen(strcpy(k, keys)) + 1;
    char *cursor = p + strlen(strcpy(p, pairs)) + 1;
    for (size_t i = 0; i < count; i++) {
        copies[i] = strcpy(cursor, names[i]);
        cursor += strlen(copies[i]) + 1;
    }
    int status = legacy ? av_set_options_string(c, s, k, p)
                        : av_opt_set_from_string(c, s, (const char *const *)copies, k, p);
    free(s);
    free(copies);
    return status;
}

static void set_names(Config *c, unsigned n, const char *first, const char *second)
{
    c->names = av_calloc(n + 1, sizeof(*c->names));
    assert(c->names);
    c->name_count = n;
    for (unsigned i = 0; i < n; i++) {
        c->names[i] = av_strdup(i == 0 ? first : i == 1 ? second : "unused");
        assert(c->names[i]);
    }
}

static int nested(const char *field, int legacy, int wide, int detached, int failure)
{
    AVClass type = cls;
    AVOption runtime_options[sizeof(opts) / sizeof(*opts)];
    /* Real option metadata can be supplied by a class built at runtime. */
    memcpy(runtime_options, opts, sizeof(opts));
    type.option = runtime_options;
    Config c = { .class = &type };
    const char *src, *const *shorthand = NULL;
    const char *target, *value, *keys = "=", *pairs = ":", *other = "done";
    enum { BLOB, MAP, NAMES, MAPS, LAYOUT, LAYOUTS } owner;
    int malformed = !strcmp(field, "blob-malformed");
    if (!strcmp(field, "blob-source") || malformed || !strcmp(field, "blob-shorthand") || !strcmp(field, "blob-keys")) {
        owner = BLOB; target = "blob"; value = "5a01";
    } else if (!strcmp(field, "dict-source") || !strcmp(field, "dict-key") || !strcmp(field, "dict-pairs")) {
        owner = MAP; target = "map"; value = "new=1";
    } else if (!strcmp(field, "array-source") || !strcmp(field, "array-shorthand")) {
        owner = NAMES; target = "names"; value = "fresh";
    } else if (!strcmp(field, "dict-array-source")) {
        owner = MAPS; target = "maps"; value = "new=1";
    } else if (!strcmp(field, "channel-source")) {
        owner = LAYOUT; target = "ch"; value = "mono";
    } else if (!strcmp(field, "channel-array-keys")) {
        owner = LAYOUTS; target = "layouts"; value = "mono";
    } else {
        return -1;
    }
    char script[1024], implicit[96];
    size_t start = wide ? 700 : 1;
    memset(script, ' ', start);
    script[0] = '!';
    const char *suffix = malformed ? ":?tail" : failure ? ":missing=bad" : "";
    snprintf(script + start, sizeof(script) - start, "%s=%s:other=done%s", target, value, suffix);
    snprintf(implicit, sizeof(implicit), "%s:done%s", value, suffix);
    unsigned count = wide ? 47 : 2;
    if (!strcmp(field, "blob-shorthand")) {
        /* Binary options can own the pointer array even when every name is
         * static. A string-array option below owns both levels. */
        c.blob_size = (count + 1) * sizeof(*shorthand);
        c.blob = av_mallocz(c.blob_size);
        assert(c.blob);
        const char **slots = (const char **)c.blob;
        slots[0] = target;
        slots[1] = "other";
        for (unsigned i = 2; i < count; i++)
            slots[i] = "unused";
        shorthand = slots;
        src = legacy ? script + 1 : implicit;
    } else if (!strcmp(field, "array-shorthand")) {
        set_names(&c, count, target, "other");
        shorthand = (const char *const *)c.names;
        src = legacy ? script + 1 : implicit;
    } else if (!strcmp(field, "blob-keys")) {
        c.blob_size = wide ? 700 : 3;
        c.blob = av_malloc(c.blob_size);
        assert(c.blob);
        memset(c.blob, '#', c.blob_size - 3);
        memcpy(c.blob + c.blob_size - 3, "=@", 3);
        keys = (const char *)c.blob;
        src = failure ? "blob=5a01:other@done:missing@bad" : "blob=5a01:other@done";
    } else if (owner == BLOB) {
        c.blob_size = strlen(script) + 1;
        c.blob = av_memdup(script, c.blob_size);
        assert(c.blob);
        src = (const char *)c.blob + 1;
    } else if (owner == NAMES) {
        set_names(&c, count, script, "unused");
        src = c.names[0] + 1;
    } else if (owner == LAYOUT || owner == LAYOUTS) {
        AVChannelLayout *layout = &c.ch;
        if (owner == LAYOUTS) {
            c.layout_count = count;
            c.layouts = av_calloc(count, sizeof(*c.layouts));
            assert(c.layouts);
            for (unsigned i = 0; i + 1 < count; i++)
                av_channel_layout_default(&c.layouts[i], 1);
            layout = &c.layouts[count - 1];
        }
        assert(av_channel_layout_custom_init(layout, count) == 0);
        char *name = layout->u.map[count - 1].name;
        if (owner == LAYOUT) {
            other = failure ? NULL : "d";
            src = strcpy(name, failure ? "ch=mono:no=x" : "ch=mono:other=d");
        } else {
            keys = strcpy(name, "=@");
            src = failure ? "layouts=mono:other@done:missing@bad" : "layouts=mono:other@done";
        }
    } else {
        AVDictionary **dict = &c.map;
        if (owner == MAPS) {
            c.maps = av_calloc(1, sizeof(*c.maps));
            assert(c.maps);
            c.map_count = 1;
            dict = c.maps;
        }
        if (!strcmp(field, "dict-pairs")) {
            script[start] = ':';
            script[start + 1] = '|';
            script[start + 2] = 0;
            assert(av_dict_set(dict, "separators", script, 0) == 0);
            pairs = av_dict_iterate(*dict, NULL)->value + 1;
            src = failure ? "map=new=1|other=done|missing=bad" : "map=new=1|other=done";
        } else {
            int key = !strcmp(field, "dict-key");
            assert(av_dict_set(dict, key ? script : "arg", key ? "arg" : script, 0) == 0);
            const AVDictionaryEntry *entry = av_dict_iterate(*dict, NULL);
            src = (key ? entry->key : entry->value) + 1;
        }
    }
    if (failure || malformed) {
        av_log_set_callback(report_error);
        av_log_set_level(AV_LOG_ERROR);
    }
    int status = set_options(&c, legacy, src, shorthand, keys, pairs, detached);
    assert(status == (malformed ? AVERROR(EINVAL) : failure ? AVERROR_OPTION_NOT_FOUND : 2));
    assert(other ? c.other && !strcmp(c.other, other) : !c.other);
    if (owner == BLOB)
        assert(c.blob_size == 2 && c.blob[0] == 0x5a && c.blob[1] == 1);
    else if (owner == NAMES)
        assert(c.name_count == 1 && !strcmp(c.names[0], "fresh"));
    else if (owner == LAYOUT || owner == LAYOUTS) {
        const AVChannelLayout mono = AV_CHANNEL_LAYOUT_MONO;
        if (owner == LAYOUTS)
            assert(c.layout_count == 1);
        assert(av_channel_layout_compare(owner == LAYOUT ? &c.ch : c.layouts, &mono) == 0);
    }
    else {
        if (owner == MAPS)
            assert(c.map_count == 1);
        const AVDictionary *d = owner == MAP ? c.map : c.maps[0];
        const AVDictionaryEntry *e = av_dict_iterate(d, NULL);
        assert(av_dict_count(d) == 1 && !strcmp(e->key, "new") && !strcmp(e->value, "1"));
    }
    printf("set %d %s=%s other=%s\n", status, target, value, c.other ? c.other : "-");
    av_opt_free(&c);
    return 0;
}

int main(int argc, char **argv)
{
    assert(argc >= 4 && argc <= 6);
    av_log_set_level(AV_LOG_QUIET);
    const char *field=argv[1];
    int legacy=atoi(argv[2]), wide=atoi(argv[3]);
    int detached = argc >= 5 && !strcmp(argv[4], "detached");
    int failure = argc == 6 && !strcmp(argv[5], "error");
    int result = nested(field, legacy, wide, detached, failure);
    if (result >= 0)
        return result;
    Config c={.class=&cls};
    const char *src, *keys="=",*pairs=":";
    const char *shorts[48]={0};
    char long_keys[384], long_pairs[384];
    int status=0;
    if (!strcmp(field,"same-output")) {
        const char *cursor="key=value:next", *start=cursor;
        char *result=NULL;
        status=av_opt_get_key_value(&cursor,keys,pairs,0,&result,&result);
        printf("pair %d %td %s\n",status,cursor-start,result);
        av_free(result);
        return 0;
    }
    if (!strcmp(field,"source") || !strcmp(field,"source-error")) {
        size_t n=wide?720:0;
        c.text=av_malloc(n+80);
        memset(c.text,' ',n);
        strcpy(c.text+n,!strcmp(field,"source-error") ? "!text=updated:other=done:missing=bad" : "!text=updated:other=done");
        src=wide?c.text:c.text+1;
        if (wide) c.text[n]=' ';
    } else if (!strcmp(field,"key-sep")) {
        size_t n=wide?700:0;
        c.keys=av_malloc(n+3); memset(c.keys,'#',n); strcpy(c.keys+n,"=@");
        keys=c.keys; src="keys=new:other@done";
    } else if (!strcmp(field,"pair-sep")) {
        size_t n=wide?700:0;
        c.pairs=av_malloc(n+3); memset(c.pairs,'#',n); strcpy(c.pairs+n,":|");
        pairs=c.pairs; src="pairs=new|other=done";
    } else if (!strcmp(field,"shorthand")) {
        c.text=av_strdup("other"); shorts[0]="text"; shorts[1]=c.text; src="updated:done";
        if (wide)
            for (size_t i=2; i<47; i++) shorts[i]="unused-name";
    } else if (!strncmp(field,"cap",3)) {
        shorts[0]="text"; shorts[1]="other";
        for (size_t i=2; i<47; i++) shorts[i]="named-shorthand";
        src="text=first:other=second";
        if (!strcmp(field,"cap-implicit")) { src="first|second"; pairs="|"; }
        if (!strcmp(field,"cap-empty"))    { src="first:second"; pairs=""; }
        if (!strcmp(field,"cap-escape"))   { src="first\\:quoted|second"; pairs=":|"; }
        if (!strcmp(field,"cap-quoted"))   { src="'first:quoted':second"; }
        if (!strcmp(field,"cap-trailing")) { src="first|second|"; pairs="|"; }
        if (!strcmp(field,"cap-unknown"))  { src="first|second|missing"; pairs="|"; }
        if (!strcmp(field,"cap-array-failure")) src="text=saved:names=a,b,c,d,e,f,g,h,i,j";
        if (!strcmp(field,"cap-separator") || !strcmp(field,"cap-both-separators")) {
            memset(long_keys, '#', sizeof(long_keys));
            strcpy(long_keys+sizeof(long_keys)-2,"=");
            keys=long_keys;
        }
        if (!strcmp(field,"cap-pair-separator") || !strcmp(field,"cap-both-separators")) {
            memset(long_pairs, '#', sizeof(long_pairs));
            strcpy(long_pairs+sizeof(long_pairs)-2,":");
            pairs=long_pairs;
        }
        if (!strcmp(field, "cap-unmodified-option")) {
            memset(long_keys, '#', sizeof(long_keys) - 2);
            strcpy(long_keys + sizeof(long_keys) - 2, "=");
            c.keys = av_strdup(long_keys);
            assert(c.keys);
            keys = c.keys;
        }
        av_max_alloc(64);
    } else {
        return 2;
    }
    status=set_options(&c,legacy,src,shorts,keys,pairs,detached);
    av_max_alloc(INT_MAX);
    if (!strcmp(field, "cap-array-failure"))
        assert(status == AVERROR(ENOMEM) && c.text && !strcmp(c.text, "saved") &&
               !c.names && !c.name_count && !c.other);
    printf("set %d text=%s other=%s keys=%s pairs=%s\n",status,c.text?c.text:"-",c.other?c.other:"-",c.keys?c.keys:"-",c.pairs?c.pairs:"-");
    fflush(stdout);
    av_opt_free(&c);
}
