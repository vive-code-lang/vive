/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_query.h>

typedef struct ViveQuery {
    void *object;
    const char *query;
    const AVOption *option;
} ViveQuery;

bool ff_vive_query_lookup(uint64_t ref, const uint8_t *name, size_t length, uint64_t *found, uint64_t *boolean)
{
    ViveQuery *q = (ViveQuery *)(uintptr_t)ref;
    q->option = av_opt_find(q->object, (const char *)name, NULL, 0, 0);
    *found = q->option != NULL;
    *boolean = q->option && q->option->type == AV_OPT_TYPE_BOOL;
    return true;
}

bool ff_vive_query_flag(uint64_t ref, uint64_t *status)
{
    ViveQuery *q = (ViveQuery *)(uintptr_t)ref;
    *status = av_opt_set_int(q->object, q->option->name, 1, 0);
    return true;
}

bool ff_vive_query_value(uint64_t ref, const uint8_t *value, size_t length, uint64_t *status)
{
    ViveQuery *q = (ViveQuery *)(uintptr_t)ref;
    *status = av_opt_set(q->object, q->option->name, (const char *)value, 0);
    return true;
}

bool ff_vive_query_notice(uint64_t ref, uint64_t which, uint64_t start, uint64_t length)
{
    ViveQuery *q = (ViveQuery *)(uintptr_t)ref;
    switch (which) {
    case 0: av_log(q->object, AV_LOG_ERROR, "Query string option '%.*s' does not exist\n", (int)length, q->query + start); break;
    case 1: av_log(q->object, AV_LOG_VERBOSE, "Ignoring unknown query string option '%.*s'\n", (int)length, q->query + start); break;
    case 2: av_log(q->object, AV_LOG_ERROR, "Non-bool query string option '%s' has no value\n", q->option->name); break;
    case 3: av_log(q->object, AV_LOG_ERROR, "Query string option '%s' value is too long\n", q->option->name); break;
    }
    return true;
}

int ff_parse_opts_from_query_string(void *obj, const char *str, int allow_unknown)
{
    ViveQuery q = { .object = obj, .query = str };
    uint8_t name[128], value[512];
    uint64_t status;
    return vive_url_query_options((uintptr_t)&q, (const uint8_t *)str, strlen(str), name, sizeof(name),
                                  value, sizeof(value), allow_unknown, AVERROR_OPTION_NOT_FOUND, AVERROR(EINVAL),
                                  &status) ? (int)status : AVERROR_BUG;
}
