/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* From FFmpeg libavutil/opt.c, Copyright (c) 2005 Michael Niedermayer. */
#include "vive_opt_listing.h"
#include "libavutil/intfloat.h"

#define LIST_PTR(v) ((void *)(uintptr_t)(v))
#define LIST_TEXT(v) ((const char *)(uintptr_t)(v))

bool ff_vive_list_next(uint64_t object, uint64_t previous, uint64_t *option)
{
    *option = (uintptr_t)av_opt_next(LIST_PTR(object), LIST_PTR(previous));
    return true;
}
bool ff_vive_list_fields(uint64_t option, uint64_t *kind, uint64_t *attrs,
                         uint64_t *name, uint64_t *unit, uint64_t *help)
{
    const AVOption *o = LIST_PTR(option);
    *kind = o->type;
    *attrs = (unsigned)o->flags;
    *name = (uintptr_t)o->name;
    *unit = (uintptr_t)o->unit;
    *help = (uintptr_t)o->help;
    return true;
}
#define LIST_FIELD(name, value)                                           \
bool ff_vive_list_read_##name(uint64_t address, uint64_t *out)           \
{                                                                        \
    const AVOption *o = LIST_PTR(address);                               \
    *out = (value);                                                      \
    return true;                                                         \
}
LIST_FIELD(kind, o->type)
LIST_FIELD(attrs, (unsigned)o->flags)
LIST_FIELD(name, (uintptr_t)o->name)
LIST_FIELD(unit, (uintptr_t)o->unit)
LIST_FIELD(help, (uintptr_t)o->help)
#undef LIST_FIELD
bool ff_vive_list_bits(uint64_t option, uint64_t *bits)
{
    const AVOption *o = LIST_PTR(option);
    memcpy(bits, &o->default_val, sizeof(*bits));
    return true;
}
bool ff_vive_list_default_text(uint64_t option, uint64_t *text)
{
    const AVOption *o = LIST_PTR(option);
    *text = (uintptr_t)o->default_val.str;
    return true;
}
bool ff_vive_list_array_text(uint64_t option, uint64_t *text)
{
    const AVOption *o = LIST_PTR(option);
    const AVOptionArrayDef *a = o->default_val.arr;
    *text = a ? (uintptr_t)a->def : 0;
    return true;
}
bool ff_vive_list_same(uint64_t a, uint64_t b, uint64_t *same)
{
    *same = !strcmp(LIST_TEXT(a), LIST_TEXT(b));
    return true;
}
bool ff_vive_list_typename(uint64_t kind, uint64_t *name)
{
    *name = (uintptr_t)opt_type_desc[kind].name;
    return true;
}
bool ff_vive_list_classname(uint64_t object, uint64_t *name)
{
    const AVClass *c = *(const AVClass **)LIST_PTR(object);
    *name = (uintptr_t)c->class_name;
    return true;
}
enum { LIST_FLAG_SIZE = 512 };
bool ff_vive_list_append(uint64_t buf, uint64_t at, uint64_t name, uint64_t *end)
{
    return vive_ff_list_append(LIST_PTR(name), strlen(LIST_TEXT(name)),
                               LIST_PTR(buf), LIST_FLAG_SIZE, at, end);
}
bool ff_vive_list_duplicate(uint64_t buf, uint64_t *text)
{
    *text = (uintptr_t)av_strdup(LIST_TEXT(buf));
    return true;
}
bool ff_vive_list_release(uint64_t value)
{
    void *ptr = LIST_PTR(value);
    av_freep(&ptr);
    return true;
}
bool ff_vive_list_query(uint64_t object, uint64_t name, uint64_t *status, uint64_t *ranges)
{
    AVOptionRanges *r = NULL;
    int ret = av_opt_query_ranges(&r, LIST_PTR(object), LIST_TEXT(name), AV_OPT_SEARCH_FAKE_OBJ);
    *status = (int64_t)ret;
    *ranges = (uintptr_t)r;
    return true;
}
bool ff_vive_list_count(uint64_t ranges, uint64_t *count)
{
    *count = (int64_t)((const AVOptionRanges *)LIST_PTR(ranges))->nb_ranges;
    return true;
}
bool ff_vive_list_endpoint(uint64_t ranges, uint64_t index, uint64_t high, uint64_t *value)
{
    const AVOptionRange *r = ((const AVOptionRanges *)LIST_PTR(ranges))->range[index];
    *value = av_double2int(high ? r->value_max : r->value_min);
    return true;
}
bool ff_vive_list_free_ranges(uint64_t ranges)
{
    AVOptionRanges *r = LIST_PTR(ranges);
    av_opt_freep_ranges(&r);
    return true;
}

/* Preserve the upstream format string and argument list when the caller
 * selects a literal or a format from a table. */
static void ff_list_log(void *logger, const char *format, ...)
{
    va_list ap;
    va_start(ap, format);
    av_vlog(logger, AV_LOG_INFO, format, ap);
    va_end(ap);
}
bool ff_vive_list_literal(uint64_t logger, uint64_t id)
{
    static const char *const tokens[] = {
        "INT_MAX", "INT_MIN", "UINT32_MAX", "I64_MAX", "I64_MIN",
        "FLT_MAX", "FLT_MIN", "-FLT_MAX", "-FLT_MIN",
        "DBL_MAX", "DBL_MIN", "-DBL_MAX", "-DBL_MIN",
        " (default ", ")", " (from ", " to ", "\n",
    };
    ff_list_log(LIST_PTR(logger), tokens[id]);
    return true;
}
bool ff_vive_list_string(uint64_t logger, uint64_t form, uint64_t text)
{
    static const char *const formats[] = {
        "%s", "     %-15s ", "%-12s ", "[%-10s]", " %s",
        " (default %s)", "\"%s\"", "%s AVOptions:\n",
    };
    ff_list_log(LIST_PTR(logger), formats[form], !text && form == 2 ? "" : LIST_TEXT(text));
    return true;
}
bool ff_vive_list_name(uint64_t logger, uint64_t name, uint64_t filter)
{
    av_log(LIST_PTR(logger), AV_LOG_INFO, "  %s%-17s ", filter ? " " : "-", LIST_TEXT(name));
    return true;
}
bool ff_vive_list_letters(uint64_t logger, uint64_t e, uint64_t d, uint64_t f, uint64_t v, uint64_t a,
                          uint64_t s, uint64_t x, uint64_t r, uint64_t b, uint64_t t, uint64_t p)
{
    av_log(LIST_PTR(logger), AV_LOG_INFO, "%c%c%c%c%c%c%c%c%c%c%c",
           (int)e, (int)d, (int)f, (int)v, (int)a, (int)s,
           (int)x, (int)r, (int)b, (int)t, (int)p);
    return true;
}

#define LIST_FORMAT(name, format, ...)                        \
bool ff_vive_list_##name(uint64_t logger, uint64_t value)     \
{                                                             \
    av_log(LIST_PTR(logger), AV_LOG_INFO, format, __VA_ARGS__); \
    return true;                                              \
}
LIST_FORMAT(signed, "%"PRId64, (int64_t)value)
LIST_FORMAT(decimal, "%g", av_int2double(value))
LIST_FORMAT(hex, "%"PRIX64, value)
LIST_FORMAT(aligned, "%-12"PRId64" ", (int64_t)value)
LIST_FORMAT(bool, "%s", get_bool_name((int)value))
LIST_FORMAT(pixel, "%s", (const char *)av_x_if_null(av_get_pix_fmt_name((int)value), "none"))
LIST_FORMAT(sample, "%s", (const char *)av_x_if_null(av_get_sample_fmt_name((int)value), "none"))
#undef LIST_FORMAT

bool ff_vive_list_rational(uint64_t logger, uint64_t value)
{
    AVRational q = av_d2q(av_int2double(value), INT_MAX);
    av_log(LIST_PTR(logger), AV_LOG_INFO, "%d/%d", q.num, q.den);
    return true;
}
bool ff_vive_list_duration(uint64_t logger, uint64_t value)
{
    char buf[25];
    format_duration(buf, sizeof(buf), (int64_t)value);
    av_log(LIST_PTR(logger), AV_LOG_INFO, "%s", buf);
    return true;
}
#undef LIST_TEXT
#undef LIST_PTR
