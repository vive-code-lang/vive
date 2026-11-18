/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avstring.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

typedef struct Context {
    const AVClass *class;
    unsigned state;
    char *value, *runtime, *readonly;
    uint8_t *binary;
    int size;
    struct Context *child;
} Context;
#define OFFSET(field) offsetof(Context, field)
static const AVOption options[] = {
    {"text", "text value", OFFSET(value), AV_OPT_TYPE_STRING},
    {"legacy", "old spelling", OFFSET(value), AV_OPT_TYPE_STRING, .flags = AV_OPT_FLAG_DEPRECATED},
    {"runtime", NULL, OFFSET(runtime), AV_OPT_TYPE_STRING, .flags = AV_OPT_FLAG_RUNTIME_PARAM},
    {"constant", NULL, OFFSET(readonly), AV_OPT_TYPE_STRING, .flags = AV_OPT_FLAG_READONLY},
    {"data", NULL, OFFSET(binary), AV_OPT_TYPE_BINARY},
    {NULL}
};
static void *child_next(void *object, void *prev)
{
    return prev ? NULL : ((Context *)object)->child;
}
static const AVClass parent_cls = {.class_name = "parent", .option = options,
    .version = LIBAVUTIL_VERSION_INT, .child_next = child_next, .state_flags_offset = OFFSET(state)};
static const AVClass tracked = {.class_name = "tracked", .option = options,
    .version = LIBAVUTIL_VERSION_INT, .state_flags_offset = OFFSET(state)};
static const AVClass untracked = {.class_name = "untracked", .option = options,
    .version = LIBAVUTIL_VERSION_INT};

static char message[512];
static void capture(void *unused, int level, const char *format, va_list list)
{
    (void)unused;
    (void)level;
    vsnprintf(message, sizeof(message), format, list);
}
static void state(const Context *obj, int status)
{
    printf("%d [%s] [%s] %d ", status, obj->value ? obj->value : "-", obj->runtime ? obj->runtime : "-", obj->size);
    for (int i = 0; i < obj->size; i++)
        printf("%02x", obj->binary[i]);
    printf(" [%s]\n", message);
    message[0] = 0;
}
static void aliases(Context *obj)
{
    static const uint8_t ascii[] = "414243";
    assert(!av_opt_set(obj, "text", "overlapping", 0));
    assert(!av_opt_set(obj, "text", obj->value + 4, 0) && !strcmp(obj->value, "lapping"));
    assert(!av_opt_set_bin(obj, "data", ascii, sizeof(ascii), 0));
    assert(!av_opt_set(obj, "data", (const char *)obj->binary + 2, 0));
    assert(obj->size == 2 && !memcmp(obj->binary, "BC", 2));
    assert(!av_opt_set_bin(obj, "data", ascii, sizeof(ascii), 0));
    assert(!av_opt_set_bin(obj, "data", obj->binary + 1, 3, 0));
    assert(obj->size == 3 && !memcmp(obj->binary, "142", 3));
}
int main(int argc, char **argv)
{
    static const char *const keys[] = {"text", "runtime", "constant", "legacy", "doesnotexist"};
    static const char *const values[] = {NULL, "", "0", "abFE", "0X", "01zz", "123456789ABC"};
    static const uint8_t raw[] = {0, 254, 128, 3};
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture);
    for (int own = 0; own < 2; own++) for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
        Context child = {.class = own ? &tracked : &untracked, .state = b};
        Context parent = {.class = &parent_cls, .state = a, .child = &child};
        for (unsigned i = 0; i < sizeof(keys) / sizeof(*keys); i++)
            state(&child, av_opt_set(&parent, keys[i], "name", AV_OPT_SEARCH_CHILDREN));
        state(&child, av_opt_set_bin(&parent, "text", raw, sizeof(raw), AV_OPT_SEARCH_CHILDREN));
        av_opt_free(&parent);
        av_opt_free(&child);
    }
    Context obj = {.class = &parent_cls};
    for (unsigned i = 0; i < sizeof(values) / sizeof(*values); i++) {
        for (int cap = 0; cap < 2; cap++) {
            assert(!av_opt_set_bin(&obj, "data", raw, sizeof(raw), 0));
            if (cap) av_max_alloc(1);
            state(&obj, av_opt_set(&obj, "data", values[i], 0));
            av_max_alloc(INT_MAX);
        }
    }
    assert(!av_opt_set(&obj, "text", "before", 0));
    assert(!av_opt_set_bin(&obj, "data", raw, sizeof(raw), 0));
    av_max_alloc(1);
    state(&obj, av_opt_set(&obj, "text", "refused", 0));
    state(&obj, av_opt_set_bin(&obj, "data", raw, sizeof(raw), 0));
    av_max_alloc(INT_MAX);
    state(&obj, av_opt_set_bin(&obj, "data", NULL, 0, 0));
    state(&obj, av_opt_set_bin(&obj, "data", raw, -1, 0));
    if (argc == 2 && !strcmp(argv[1], "aliases"))
        aliases(&obj);
    av_opt_free(&obj);
    return 0;
}
