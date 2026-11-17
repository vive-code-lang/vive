/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/internal.h"

typedef struct Context {
    const AVClass *cls;
    int offset;
} Context;
static int once_state, depth;

static void record(char name, void *obj, int level, const char *fmt, va_list args)
{
    char text[512];
    int size = vsnprintf(text, sizeof(text), fmt, args);
    if (size < 0 || (size_t)size >= sizeof(text)) abort();
    printf("%c %d %d %d %s | %s\n", name, obj != NULL, level, once_state, fmt, text);
}

static void second(void *obj, int level, const char *fmt, va_list args)
{
    record('B',obj,level,fmt,args);
}
static void first(void *obj, int level, const char *fmt, va_list args)
{
    record('A',obj,level,fmt,args);
    if (!strcmp(fmt,"feature %.*s=%d")) {
        ((Context *)obj)->offset = 17;
        av_log_set_callback(second);
    } else if (!strcmp(fmt,"once %d") && !depth) {
        depth = 1;
        av_log_once(obj, 31, 32, &once_state, "nested %d", 1);
        depth = 0;
    }
}
static void by_list(void *obj, int level, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    av_vlog(obj, level, fmt, args);
    va_end(args);
}

int main(void)
{
    static const int levels[] = { INT_MIN, AV_LOG_QUIET, 0, AV_LOG_FATAL-1, AV_LOG_FATAL,
                                  AV_LOG_INFO, AV_LOG_TRACE, AV_LOG_INFO | AV_LOG_C(243) };
    static const int versions[] = { -1, 0x320f01, 0x320f02, 0x3c0064 };
    AVClass cls = { .class_name="layout", .category=AV_CLASS_CATEGORY_DEMUXER };
    struct Enclosing { int before; Context item; } root = { -13, { &cls, 11 } };
    Context *obj = &root.item;
    int fields[] = { 0, offsetof(Context,offset), -(int)offsetof(struct Enclosing,item) };

    printf("default %d %d %s %d\n", av_log_get_level(), av_log_get_flags(),
           av_default_item_name(obj), av_default_get_category(obj));
    av_log_set_level(AV_LOG_QUIET);
    av_log_set_flags(AV_LOG_SKIP_REPEATED | AV_LOG_PRINT_LEVEL);
    printf("set %d %d\n",av_log_get_level(),av_log_get_flags());
    av_log_set_callback(first);
    for (size_t v=0;v<sizeof(versions)/sizeof(*versions);v++) {
        cls.version = versions[v];
        for (size_t f=0;f<sizeof(fields)/sizeof(*fields);f++) {
            cls.log_level_offset_offset = fields[f];
            for (size_t l=0;l<sizeof(levels)/sizeof(*levels);l++)
                by_list(obj, levels[l], "level %d %02x/%llu", levels[l], 7, 91ULL);
        }
    }
    by_list(NULL, AV_LOG_ERROR, "no object");
    obj->cls = NULL;
    av_log(obj, AV_LOG_WARNING, "no class");
    obj->cls = &cls;
    cls.log_level_offset_offset = offsetof(Context,offset);
    av_log_once(obj, 12, 42, &once_state, "once %d", 4);
    av_log_once(obj, 12, 42, &once_state, "once %d", 5);
    av_log_set_callback(NULL);
    once_state = 0;
    av_log_once(obj, 0, 8, &once_state, "hidden");
    printf("muted once %d\n",once_state);

    av_log_set_callback(first);
    avpriv_request_sample(obj, "feature %.*s=%d", 3, "image", 17);
    av_log_set_callback(first);
    avpriv_report_missing_feature(obj, "profile %d", 19);
    av_log_set_callback(av_log_default_callback);
    return 0;
}
