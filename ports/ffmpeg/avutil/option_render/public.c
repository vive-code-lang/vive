/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Differential client for the public AVOption string getter. */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/pixfmt.h"
#include "libavutil/samplefmt.h"

typedef struct Fields {
    const AVClass *class;
    int flag, i, boolean;
    unsigned u;
    int64_t wide, duration;
    uint64_t uwide;
    double real;
    float small;
    AVRational ratio;
    char *str;
    uint8_t *bin;
    int len;
    AVDictionary *dict;
    int image[2];
    enum AVPixelFormat pixel;
    enum AVSampleFormat sample;
    uint8_t color[4];
    AVChannelLayout channel;
    char **list;
    unsigned count;
    double *values;
    unsigned nb_values;
} Fields;

#define FIELD(name, member, type) { name, NULL, offsetof(Fields, member), AV_OPT_TYPE_##type }
static const AVOptionArrayDef list_def = { .sep = '|' };
static const AVOption opts[] = {
    FIELD("flags", flag, FLAGS), FIELD("i", i, INT), FIELD("u", u, UINT),
    FIELD("bool", boolean, BOOL), FIELD("i64", wide, INT64), FIELD("u64", uwide, UINT64),
    FIELD("double", real, DOUBLE), FIELD("float", small, FLOAT), FIELD("q", ratio, RATIONAL),
    FIELD("rate", ratio, VIDEO_RATE), FIELD("str", str, STRING), FIELD("data", bin, BINARY),
    FIELD("dict", dict, DICT), FIELD("dim", image, IMAGE_SIZE), FIELD("pixel", pixel, PIXEL_FMT),
    FIELD("sample", sample, SAMPLE_FMT), FIELD("duration", duration, DURATION),
    FIELD("color", color, COLOR), FIELD("ch", channel, CHLAYOUT),
    { "list", NULL, offsetof(Fields, list), AV_OPT_TYPE_FLAG_ARRAY | AV_OPT_TYPE_STRING,
      { .arr = &list_def } },
    { "values", NULL, offsetof(Fields, values), AV_OPT_TYPE_FLAG_ARRAY | AV_OPT_TYPE_DOUBLE },
    { "old", "Use i", offsetof(Fields, i), AV_OPT_TYPE_INT, .flags = AV_OPT_FLAG_DEPRECATED },
    { "invalid", NULL, offsetof(Fields, i), 88 },
    { "zero_offset", NULL, 0, AV_OPT_TYPE_INT },
    { "negative_offset", NULL, -1, AV_OPT_TYPE_STRING },
    { "const", NULL, 0, AV_OPT_TYPE_CONST, { .i64 = INT64_MIN }, .unit = "group" },
    { NULL }
};

static const AVClass leaf_class = {
    .class_name = "Render", .item_name = av_default_item_name, .option = opts,
    .version = LIBAVUTIL_VERSION_INT,
};

typedef struct Parent {
    const AVClass *class;
    Fields *leaf;
} Parent;

static void *child(void *object, void *previous)
{
    return previous ? NULL : ((Parent *)object)->leaf;
}

static const AVClass parent_class = {
    .class_name = "Parent", .item_name = av_default_item_name, .child_next = child,
    .version = LIBAVUTIL_VERSION_INT,
};

static void show(void *obj, const char *name, int flags)
{
    static uint8_t sentinel;
    uint8_t *out = &sentinel;
    int ret = av_opt_get(obj, name, flags, &out);
    printf("%s %d %d %s\n", name, flags, ret,
           out == &sentinel ? "[unchanged]" : out ? (char *)out : "[null]");
    if (out != &sentinel)
        av_free(out);
}

int main(void)
{
    Fields f = {
        .class = &leaf_class, .flag = (int)0xdeadbeefu, .i = INT_MIN, .boolean = INT_MIN,
        .u = UINT_MAX, .wide = INT64_MIN, .uwide = UINT64_MAX, .real = -0.0, .small = -0.0000005f,
        .ratio = { INT_MIN, -1 }, .image = { -2, INT_MAX }, .pixel = AV_PIX_FMT_YUV420P,
        .sample = AV_SAMPLE_FMT_S16P, .color = { 254, 220, 1, 170 }, .channel = AV_CHANNEL_LAYOUT_STEREO,
    };
    Parent p = { &parent_class, &f };
    uint8_t bytes[256];
    char *items[] = { "a|b", "", "\\q", NULL };
    double values[] = { DBL_MAX, -0.0, 1.0 / 3.0 };
    char *rendered[3] = { NULL };
    static const int64_t durations[] = {
        INT64_MIN, INT64_MIN + 1, -3600000001LL, -3600000000LL, -60000001, -60000000,
        -1000000, -1, 0, 1, 10, 100, 1000000, 59000000, 60000000, 60000001, 60010000,
        3599999999LL, 3600000000LL, 3600000001LL, 9000000000LL, INT64_MAX - 1, INT64_MAX,
    };

    for (const AVOption *o = opts; o->name; o++)
        show(&f, o->name, 0);
    for (size_t i = 0; i < sizeof(durations) / sizeof(*durations); i++) {
        f.duration = durations[i];
        show(&f, "duration", 0);
    }
    f.boolean = 0;
    show(&f, "bool", 0);
    f.boolean = INT_MAX;
    show(&f, "bool", 0);
    f.real = DBL_MAX;
    show(&f, "double", 0);
    f.real = INFINITY;
    show(&f, "double", 0);
    f.real = NAN;
    show(&f, "double", 0);
    f.pixel = AV_PIX_FMT_NONE;
    f.sample = AV_SAMPLE_FMT_NONE;
    show(&f, "pixel", 0);
    show(&f, "sample", 0);
    show(&f, "missing", 0);
    show(NULL, "i", 0);
    show(&f.class, "i", AV_OPT_SEARCH_FAKE_OBJ);
    show(&p, "i", AV_OPT_SEARCH_CHILDREN);
    show(&p, "i", 0);
    const char *const nullable[] = { "str", "data", "dict", "list" };
    for (unsigned i = 0; i < 4; i++)
        show(&f, nullable[i], AV_OPT_ALLOW_NULL);
    char empty[] = "";
    f.str = empty;
    show(&f, "str", AV_OPT_ALLOW_NULL);
    f.str = "aliased source";
    char *original = f.str;
    int ret = av_opt_get(&f, "str", 0, (uint8_t **)&f.str);
    printf("alias %d %d %s\n", ret, f.str != original, f.str);
    av_free(f.str);
    f.str = "allocation refused";
    for (unsigned i = 0; i < sizeof(bytes); i++)
        bytes[i] = i;
    f.bin = bytes;
    f.len = sizeof(bytes);
    show(&f, "data", AV_OPT_ALLOW_NULL);
    f.len = INT_MAX;
    show(&f, "data", 0);
    f.len = -1;
    show(&f, "data", 0);
    f.len = 0;
    show(&f, "data", AV_OPT_ALLOW_NULL);
    f.len = 32;
    av_dict_set(&f.dict, "a:b", "c=d", 0);
    av_dict_set(&f.dict, "\\", "tail", 0);
    show(&f, "dict", AV_OPT_ALLOW_NULL);
    f.list = items;
    f.count = 4;
    show(&f, "list", AV_OPT_ALLOW_NULL);
    f.values = values;
    f.nb_values = 3;
    show(&f, "values", 0);
    ret = av_opt_get_array(&f, "values", 0, 0, 3, AV_OPT_TYPE_STRING, rendered);
    printf("converted %d\n", ret);
    for (unsigned i = 0; i < 3; i++) {
        printf("element %u %s\n", i, rendered[i]);
        av_free(rendered[i]);
    }
    av_max_alloc(0);
    show(&f, "i", 0);
    for (unsigned i = 0; i < 4; i++)
        show(&f, nullable[i], 0);
    f.count = 0;
    show(&f, "list", 0);
    show(&f, "list", AV_OPT_ALLOW_NULL);
    av_max_alloc(SIZE_MAX);
    av_dict_free(&f.dict);
    return 0;
}
