/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <errno.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct Test {
    const AVClass *cls;
    int value;
    int calls;
} Test;
#define O(t) {#t, NULL, offsetof(Test, value), t, {.i64=0}, -7.25, 23.75}
static const AVOption options[] = {
    O(AV_OPT_TYPE_FLAGS), O(AV_OPT_TYPE_INT), O(AV_OPT_TYPE_UINT), O(AV_OPT_TYPE_INT64),
    O(AV_OPT_TYPE_DOUBLE), O(AV_OPT_TYPE_FLOAT), O(AV_OPT_TYPE_STRING), O(AV_OPT_TYPE_RATIONAL),
    O(AV_OPT_TYPE_BINARY), O(AV_OPT_TYPE_DICT), O(AV_OPT_TYPE_UINT64), O(AV_OPT_TYPE_CONST),
    O(AV_OPT_TYPE_IMAGE_SIZE), O(AV_OPT_TYPE_PIXEL_FMT), O(AV_OPT_TYPE_SAMPLE_FMT),
    O(AV_OPT_TYPE_VIDEO_RATE), O(AV_OPT_TYPE_DURATION), O(AV_OPT_TYPE_COLOR), O(AV_OPT_TYPE_BOOL),
    O(AV_OPT_TYPE_CHLAYOUT), O(AV_OPT_TYPE_FLAG_ARRAY | AV_OPT_TYPE_INT), {NULL}
};
static int custom(AVOptionRanges **output, void *obj, const char *key, int flags)
{
    Test *o = obj;
    o->calls++;
    if (!strcmp(key, "fail"))
        return AVERROR(EAGAIN);
    int components = (flags & AV_OPT_MULTI_COMPONENT_RANGE) ? 3 : 1;
    AVOptionRanges *result = av_mallocz(sizeof(*result));
    result->nb_ranges = 2;
    result->nb_components = 19;
    result->range = av_calloc(components * 2, sizeof(*result->range));
    for (int i = 0; i < components * 2; i += 2) {
        AVOptionRange *p = result->range[i] = av_mallocz(sizeof(*p));
        p->str = av_strdup("level");
        p->value_min = i + 0.25;
        p->value_max = i + 0.75;
        p->is_range = i != 0;
    }
    *output = result;
    return components;
}
static const AVClass plain = {.class_name="plain", .option=options, .version=LIBAVUTIL_VERSION_INT};
static const AVClass used = {.class_name="custom", .option=options, .version=LIBAVUTIL_VERSION_INT,
                             .query_ranges=custom};
#if defined(__linux__)
static int fail_at, calls;
void *__real_av_mallocz(size_t) __attribute__((weak));
void *__wrap_av_mallocz(size_t size)
{
    if (fail_at && ++calls == fail_at)
        return NULL;
    return __real_av_mallocz(size);
}
#endif

static int query(Test *o, const char *key, int flags, int direct)
{
    AVOptionRanges *const marker = (AVOptionRanges *)(uintptr_t)1;
    AVOptionRanges *r = marker;
    int status = direct ? av_opt_query_ranges_default(&r, o, key, flags) :
                          av_opt_query_ranges(&r, o, key, flags);
    printf("%s %d %d %d %d %d\n",key,flags,direct,status,o->calls,r == marker ? 2 : !!r);
    if (status < 0)
        return 0;
    printf("%d %d\n",r->nb_ranges,r->nb_components);
    for (int i=0; i<r->nb_components*r->nb_ranges; i++) {
        AVOptionRange *v = r->range[i];
        if (!v) { puts("-"); continue; }
        printf("%d %s %016"PRIx64" %016"PRIx64" %016"PRIx64" %016"PRIx64"\n",
               v->is_range,v->str ? v->str : "-",av_double2int(v->value_min),av_double2int(v->value_max),
               av_double2int(v->component_min),av_double2int(v->component_max));
    }
    av_opt_freep_ranges(&r);
    if (r) return 1;
    av_opt_freep_ranges(&r);
    return 0;
}
int main(void)
{
    Test object = {&plain};
    for (int extra = 0; extra <= 1; extra++)
        for (int direct = 0; direct <= 1; direct++) {
            int flags = extra ? AV_OPT_MULTI_COMPONENT_RANGE : 0;
            for (const AVOption *o = options; o->name; ++o)
                if (query(&object,o->name,flags,direct)) return 1;
            if (query(&object,"unknown",flags,direct)) return 1;
        }
    object.cls = &used;
    if (query(&object,"custom",0,0) || query(&object,"custom",AV_OPT_MULTI_COMPONENT_RANGE,0) ||
        query(&object,"fail",0,0) || query(&object,"AV_OPT_TYPE_STRING",0,1))
        return 1;
#if defined(__linux__)
    for (int stage=1; __real_av_mallocz && stage<=4; stage++) {
        calls=0;fail_at=stage;
        if(query(&object,"AV_OPT_TYPE_RATIONAL",0,1)) return 1;
        printf("allocator calls %d\n",calls);
    }
#endif
    return 0;
}
