/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/error.h"
#include "libavutil/opt.h"

#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef union Value {
    int i;
    unsigned u;
    int64_t i64;
    uint64_t u64;
    float f;
    double d;
    AVRational q;
} Value;

typedef struct Object {
    const AVClass *class;
    Value value;
    struct Object *child;
} Object;

#define OPT(n, t, def, lo, hi, flags, unit) \
    {n, NULL, offsetof(Object, value), AV_OPT_TYPE_##t, def, lo, hi, flags, unit}
#define CONSTANT(n, v, u, f) {n, "fixture constant", 0, AV_OPT_TYPE_CONST, {.i64=v}, 0, 0, f, u}
static const AVOption options[] = {
    OPT("flags", FLAGS, {.i64=5}, 0, UINT32_MAX, 0, "bits"),
    OPT("int", INT, {.i64=7}, -120, 120, AV_OPT_FLAG_CHILD_CONSTS, "values"),
    OPT("local", INT, {.i64=5}, -120, 120, 0, "values"),
    OPT("i64", INT64, {.i64=12345678901}, (double)INT64_MIN, (double)INT64_MAX, 0, NULL),
    OPT("u32", UINT, {.i64=19}, 0, UINT32_MAX, 0, NULL),
    OPT("u64", UINT64, {.i64=37}, 0, (double)UINT64_MAX, 0, NULL),
    OPT("float", FLOAT, {.dbl=-1.25}, -64, 64, 0, NULL),
    OPT("double", DOUBLE, {.dbl=2.125}, -64, 64, 0, NULL),
    OPT("q", RATIONAL, {.dbl=.75}, -16, 16, 0, NULL),
    CONSTANT("low", 1, "bits", 0), CONSTANT("top", 2147483648LL, "bits", 0),
    CONSTANT("same", 3, "values", 0),
    CONSTANT("old", 9, "values", AV_OPT_FLAG_DEPRECATED),
    CONSTANT("two+three", 17, "values", 0),
    CONSTANT("foreign", 33, "other", 0), {0}
};
static const AVOption children[] = {
    OPT("nested", INT, {.i64=2}, -120, 120, 0, "values"),
    CONSTANT("same", 41, "values", 0),
    CONSTANT("kid", 31, "values", AV_OPT_FLAG_DEPRECATED), {0}
};

static void *child_next(void *obj, void *previous)
{
    return previous ? NULL : ((Object *)obj)->child;
}
static const AVClass root_class = {.class_name="root", .item_name=av_default_item_name,
    .option=options, .version=LIBAVUTIL_VERSION_INT, .child_next=child_next};
static const AVClass child_class = {.class_name="child", .item_name=av_default_item_name,
    .option=children, .version=LIBAVUTIL_VERSION_INT};

static void logger(void *context, int level, const char *format, va_list args)
{
    const AVClass *class = context ? *(const AVClass **)context : NULL;
    printf("log %d %s ", level, class ? class->class_name : "-");
    vprintf(format, args);
}

static int evaluate(Object *obj, const AVOption *o, const char *text, Value *out)
{
    switch (o->type) {
    case AV_OPT_TYPE_FLAGS:    return av_opt_eval_flags(obj, o, text, &out->i);
    case AV_OPT_TYPE_INT:      return av_opt_eval_int(obj, o, text, &out->i);
    case AV_OPT_TYPE_INT64:    return av_opt_eval_int64(obj, o, text, &out->i64);
    case AV_OPT_TYPE_UINT:     return av_opt_eval_uint(obj, o, text, &out->u);
    case AV_OPT_TYPE_FLOAT:    return av_opt_eval_float(obj, o, text, &out->f);
    case AV_OPT_TYPE_DOUBLE:   return av_opt_eval_double(obj, o, text, &out->d);
    default:                   return av_opt_eval_q(obj, o, text, &out->q);
    }
}

static void report(int ret, enum AVOptionType type, Value v)
{
    uint32_t f;
    uint64_t d;
    if (!ret) printf("ok ");
    else if (ret == AVERROR(EINVAL)) printf("EINVAL ");
    else if (ret == AVERROR(ERANGE)) printf("ERANGE ");
    else if (ret == AVERROR_PATCHWELCOME) printf("PATCHWELCOME ");
    else printf("error(%d) ", ret);
    switch (type) {
    case AV_OPT_TYPE_FLAGS: printf("%08x\n", (unsigned)v.i); break;
    case AV_OPT_TYPE_INT: printf("%d\n", v.i); break;
    case AV_OPT_TYPE_UINT: printf("%u\n", v.u); break;
    case AV_OPT_TYPE_UINT64: printf("%"PRIu64"\n", v.u64); break;
    case AV_OPT_TYPE_INT64: printf("%"PRId64"\n", v.i64); break;
    case AV_OPT_TYPE_FLOAT: memcpy(&f, &v.f, sizeof(f)); printf("%08"PRIx32"\n", f); break;
    case AV_OPT_TYPE_DOUBLE: memcpy(&d, &v.d, sizeof(d)); printf("%016"PRIx64"\n", d); break;
    default: printf("%d/%d\n", v.q.num, v.q.den);
    }
}

static void run(Object *root, const char *name, const char *text)
{
    Object *target;
    void *owner = NULL;
    const AVOption *o = av_opt_find2(root, name, NULL, 0, AV_OPT_SEARCH_CHILDREN, &owner);
    target = owner;
    Value seed = {.i=18}, out;
    if (o->type == AV_OPT_TYPE_INT64) seed.i64 = -12345678901;
    if (o->type == AV_OPT_TYPE_UINT64) seed.u64 = 18;
    if (o->type == AV_OPT_TYPE_FLOAT) seed.f = 3.25f;
    if (o->type == AV_OPT_TYPE_DOUBLE) seed.d = -4.125;
    if (o->type == AV_OPT_TYPE_RATIONAL) seed.q = (AVRational){17, 9};
    out = target->value = seed;
    int ret;
    if (o->type != AV_OPT_TYPE_UINT64) {
        printf("eval %s [%s]\n", name, text);
        ret = evaluate(target, o, text, &out);
        report(ret, o->type, out);
    }
    printf("set %s [%s]\n", name, text);
    ret = av_opt_set(root, name, text, AV_OPT_SEARCH_CHILDREN);
    report(ret, o->type, target->value);
}

static void budget(unsigned count)
{
    AVOption table[64] = {options[1], CONSTANT("outside", 1, "other", 0),
                         CONSTANT("unitless", 2, NULL, 0)};
    char names[59][8];
    AVClass class = root_class;
    class.option = table;
    Object root = {.class=&class};
    for (unsigned i = 0; i < count; i++) {
        snprintf(names[i], sizeof(names[i]), "c%02u", i);
        table[3+i] = (AVOption)CONSTANT(names[i], i, "values", 0);
    }
    printf("constants %u\n", count);
    run(&root, "int", names[count-1]);
    run(&root, "int", "c57+1");
    run(&root, "int", "default");
}

int main(void)
{
    Object child = {.class=&child_class}, root = {.class=&root_class, .child=&child};
    av_log_set_callback(logger);
    static const char *const types[] = {"flags", "int", "i64", "u32", "u64", "float", "double", "q"};
    static const char *const common[] = {"default", "max", "min", "none", "all", "1+2*3", "0.5", "bad"};
    for (size_t i = 0; i < sizeof(types)/sizeof(*types); i++)
        for (size_t j = 0; j < sizeof(common)/sizeof(*common); j++)
            run(&root, types[i], common[j]);
    static const char *const cases[][2] = {
        {"int","same"}, {"int","same+1"}, {"local","same"}, {"int","kid"}, {"local","kid"},
        {"int","kid+1"}, {"int","old"}, {"int","old+1"}, {"int","two+three"},
        {"int","foreign"}, {"nested","kid"}, {"nested","same+1"}, {"nested","old"},
        {"int","121"}, {"int","-121"}, {"i64","9223372036854775808"},
        {"i64","18446744073709551615"}, {"i64","-9223372036854775808"},
        {"double","-0.0"}, {"float","1/3"}, {"q","6/8"}, {"q","6:8"}, {"q","  +6/  +8"},
        {"q","6/-8"}, {"q","6:-8"}, {"q","6/8 "}, {"q","6:8 "}, {"q","6 /8"},
        {"q","1:\v+2"}, {"q","\f-1:2"}, {"q","9223372036854775808:2"},
        {"q","-9223372036854775809:2"}, {"q","2147483648:2"}, {"q","1:0"}, {"q","1/0"}, {"q","0/0"}, {"q","17:1"},
        {"flags","+low"}, {"flags","-low"}, {"flags","top+low-top"},
        {"flags","none+low+bad"}, {"flags","top-low+4294967296"}, {"flags","1.25"},
        {"flags","+1.75"}, {"flags","4294967296"}, {"flags","-1"}, {"flags","--1"},
        {"flags","1+-2"}, {"flags","+"}, {"flags",""}, {"flags","1+"}
    };
    for (size_t i = 0; i < sizeof(cases)/sizeof(*cases); i++)
        run(&root, cases[i][0], cases[i][1]);
    for (int width = 254; width <= 256; width++) {
        char text[264];
        snprintf(text, sizeof(text), "%0*d+2", width, 13);
        run(&root, "flags", text);
    }
    for (int width = 511; width <= 513; width++) {
        char ratio[520];
        snprintf(ratio, sizeof(ratio), "%0*d:2", width, 1);
        run(&root, "q", ratio);
    }
    /* An accepted term can overwrite the terminator of the next term. */
    for (int offset = 0; offset < 2; offset++) {
        int words[8] = {0};
        memcpy(words, "1+2+4+8", 8);
        int ret = av_opt_eval_flags(&root, &options[0], (const char *)words, &words[offset]);
        printf("overlap %d ", offset);
        report(ret, AV_OPT_TYPE_FLAGS, (Value){ .i = words[offset] });
    }
    budget(58);
    budget(59);
    return 0;
}
