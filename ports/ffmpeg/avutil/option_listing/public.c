/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the public callback sequence, including each original printf
 * format, the logger object, the adjusted level, and the formatted bytes. */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct Test { const AVClass *class; int log_offset; struct Test *child; } Test;
static Test sink, root, leaf;
static int deny_ranges;
static char long_name[530];
#define E AV_OPT_FLAG_ENCODING_PARAM
#define A AV_OPT_FLAG_AUDIO_PARAM
#define F AV_OPT_FLAG_FILTERING_PARAM
#define P AV_OPT_FLAG_DEPRECATED
#define FLAGS (E | A | F)
#define INT_OPT(name, type, value, flags, unit) \
    { name, "help", 8, AV_OPT_TYPE_##type, { .i64 = value }, -10, 100, flags, unit }
#define DBL_OPT(name, type, value) \
    { name, NULL, 8, AV_OPT_TYPE_##type, { .dbl = value }, -1, 1, E }
#define STR_OPT(name, type, text) \
    { name, NULL, 8, AV_OPT_TYPE_##type, { .str = text }, 0, 0, A }
static const AVOptionArrayDef array = { .def = "1|2", .sep = '|' };
static AVOption opts[] = {
    INT_OPT("same", CONST, 1, E, "other"),
    INT_OPT("flags", FLAGS, 7, FLAGS, "group"),
    INT_OPT("one", CONST, 1, E, "group"),
    INT_OPT("either", CONST, 3, F, "group"),
    INT_OPT("hidden", CONST, 4, 0, "group"),
    INT_OPT("integer", INT, 1, E, "group"),
    INT_OPT("different", INT64, -3, A, "other"),
    INT_OPT("bitmask", FLAGS, -1, E, NULL),
    INT_OPT("combined", FLAGS, 3, E, "long"),
    INT_OPT("prefix", CONST, 1, E, "long"),
    INT_OPT(long_name, CONST, 2, E, "long"),
    INT_OPT("implicit", INT64, INT64_MIN, F, NULL),
    INT_OPT("imax", UINT64, INT64_MAX, F, NULL),
    INT_OPT("min", INT, INT_MIN, F, NULL),
    INT_OPT("max", INT, INT_MAX, F, NULL),
    INT_OPT("umax", UINT, UINT32_MAX, F, NULL),
    INT_OPT("spare", INT, 100, F, NULL),
    INT_OPT("switch", BOOL, -1, FLAGS | P, NULL),
    INT_OPT("duration", DURATION, INT64_MIN + 1, F, NULL),
    INT_OPT("pixel", PIXEL_FMT, -1, E, NULL),
    INT_OPT("sample", SAMPLE_FMT, -1, E, NULL),
    DBL_OPT("fltmax", FLOAT, FLT_MAX), DBL_OPT("fltmin", FLOAT, FLT_MIN),
    DBL_OPT("nfltmax", DOUBLE, -FLT_MAX), DBL_OPT("nfltmin", DOUBLE, -FLT_MIN),
    DBL_OPT("dblmax", DOUBLE, DBL_MAX), DBL_OPT("dblmin", DOUBLE, DBL_MIN),
    DBL_OPT("ndblmax", DOUBLE, -DBL_MAX), DBL_OPT("ndblmin", DOUBLE, -DBL_MIN),
    DBL_OPT("imax-as-float", DOUBLE, INT_MAX), DBL_OPT("imin-as-float", DOUBLE, INT_MIN),
    DBL_OPT("u32max-as-float", DOUBLE, UINT32_MAX), DBL_OPT("i64max-as-float", DOUBLE, (double)INT64_MAX),
    DBL_OPT("i64min-as-float", DOUBLE, INT64_MIN), DBL_OPT("negative-zero", DOUBLE, -0.0),
    DBL_OPT("not-a-number", DOUBLE, NAN), DBL_OPT("ratio", RATIONAL, 0.125),
    STR_OPT("text", STRING, "abc"), STR_OPT("empty", STRING, ""), STR_OPT("unset", STRING, NULL),
    STR_OPT("dictionary", DICT, "k=v"), STR_OPT("ch", CHLAYOUT, "stereo"),
    STR_OPT("color", COLOR, "cyan"), STR_OPT("size", IMAGE_SIZE, "1x2"),
    STR_OPT("rate", VIDEO_RATE, "3/2"), STR_OPT("bytes", BINARY, "cafe"),
    { "array", "two", 8, AV_OPT_TYPE_INT | AV_OPT_TYPE_FLAG_ARRAY, { .arr = &array }, 0, 10, F, "group" },
    { "empty-array", NULL, 8, AV_OPT_TYPE_INT | AV_OPT_TYPE_FLAG_ARRAY, { .arr = NULL }, 0, 0, F },
    { "unknown", NULL, 8, 99, { .i64 = 0 }, 0, 0, F },
    { "every-bit", "all", 8, AV_OPT_TYPE_INT, { .i64 = 1 }, 0, 2, -1 },
    { NULL }
};
static AVOption live_opts[] = {
    INT_OPT("live", INT, 7, E, NULL),
    INT_OPT("seven", CONST, 7, E, "live"),
    { NULL }
};
static int observing_live;
static const AVOption child_opts[] = { INT_OPT("child-only", INT, 17, E, NULL), { NULL } };

static void escaped(const char *text)
{
    for (; *text; text++) {
        if (*text == '\n' || *text == '\\') {
            putchar('\\');
            putchar(*text == '\n' ? 'n' : '\\');
        } else
            putchar(*text);
    }
}

static void capture(void *context, int level, const char *fmt, va_list args)
{
    char text[2048];
    vsnprintf(text, sizeof(text), fmt, args);
    printf("log %s %d |", context == &sink ? "sink" : context ? "other" : "null", level);
    escaped(fmt);
    fputs("|", stdout);
    escaped(text);
    puts("|");
    /* The application owns the mutable class table. Each callback observes
     * changes made by the previous callback while the public call is active. */
    if (observing_live && !strcmp(fmt, "  %s%-17s "))
        live_opts[0].flags |= A;
    if (observing_live && !strcmp(fmt, " (default "))
        live_opts[0].default_val.i64 = -1;
}

static int ranges(AVOptionRanges **out, void *obj, const char *key, int flags)
{
    printf("query %s %s %d\n", ((Test *)obj)->class->class_name, key, flags);
    if (observing_live && !strcmp(key, "live")) {
        live_opts[0].type = AV_OPT_TYPE_BOOL;
        live_opts[0].unit = "live";
    }
    if (deny_ranges || strcmp(key, "integer"))
        return AVERROR(EAGAIN);
    AVOptionRanges *r = av_mallocz(sizeof(*r));
    r->nb_ranges = 2;
    r->range = av_calloc(2, sizeof(*r->range));
    for (int i = 0; i < 2; i++)
        r->range[i] = av_mallocz(sizeof(*r->range[i]));
    r->range[0]->value_min = INT64_MIN;
    r->range[0]->value_max = (double)INT64_MAX;
    r->range[1]->value_min = -0.25;
    r->range[1]->value_max = DBL_MAX;
    *out = r;
    return 1;
}
static void *child_next(void *parent, void *previous)
{
    puts("child_next");
    return previous ? NULL : ((Test *)parent)->child;
}

static const AVClass output_class = {
    .class_name = "logger", .item_name = av_default_item_name, .version = LIBAVUTIL_VERSION_INT,
    .log_level_offset_offset = offsetof(Test, log_offset),
};
static const AVClass parent_class = {
    .class_name = "Top", .item_name = av_default_item_name, .option = opts,
    .version = LIBAVUTIL_VERSION_INT, .query_ranges = ranges, .child_next = child_next,
};
static const AVClass live_class = {
    .class_name = "Live", .item_name = av_default_item_name, .option = live_opts,
    .version = LIBAVUTIL_VERSION_INT, .query_ranges = ranges,
};
static const AVClass child_class = {
    .class_name = "Child", .item_name = av_default_item_name, .option = child_opts,
    .version = LIBAVUTIL_VERSION_INT, .query_ranges = ranges,
};

int main(void)
{
    memset(long_name, 'x', sizeof(long_name) - 1);
    sink = (Test){ &output_class, 3, NULL };
    leaf = (Test){ &child_class, 0, NULL };
    root = (Test){ &parent_class, 0, &leaf };
    av_log_set_callback(capture);
    printf("null %d\n", av_opt_show2(NULL, &sink, -1, 0));
    printf("zero %d\n", av_opt_show2(&root, &sink, 0, 0));
    printf("all %d\n", av_opt_show2(&root, &sink, -1, 0));
    printf("include/reject %d\n", av_opt_show2(&root, NULL, A | F, P));
    Test *child = av_opt_child_next(&root, NULL);
    printf("child %d\n", av_opt_show2(child, &sink, E, 0));
    deny_ranges = 1;
    av_max_alloc(0);
    printf("refusal %d\n", av_opt_show2(&root, &sink, E, F | P));
    av_max_alloc(SIZE_MAX);
    observing_live = 1;
    Test live = { &live_class, 0, NULL };
    printf("mutable %d\n", av_opt_show2(&live, &sink, E, 0));
    av_log_set_callback(av_log_default_callback);
    return 0;
}
