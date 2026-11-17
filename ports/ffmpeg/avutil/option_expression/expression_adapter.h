/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_expression.h"
#include "libavutil/intfloat.h"

typedef struct ViveOptionExpression {
    void *object, *target, *destination;
    const AVOption *option;
    const char *cursor;
    char token[256];
    const char *names[64];
    double values[64];
} ViveOptionExpression;

static ViveOptionExpression *expr_state(uint64_t state)
{
    return (ViveOptionExpression *)(uintptr_t)state;
}

bool ff_vive_expr_decimal(uint64_t state, uint64_t at, uint64_t *valid,
                          uint64_t *next, uint64_t *value)
{
    int n = 0, consumed = 0;
    *valid = sscanf(expr_state(state)->cursor + at, "%d%n", &n, &consumed) == 1;
    *next = at + consumed;
    *value = (int64_t)n;
    return true;
}

bool ff_vive_expr_term(uint64_t state, uint64_t start, uint64_t length, uint64_t *name)
{
    ViveOptionExpression *s = expr_state(state);
    const char *spelling = s->cursor + start;
    if (length) {
        memcpy(s->token, spelling, length);
        s->token[length] = 0;
        spelling = s->token;
    }
    *name = (uintptr_t)spelling;
    return true;
}

bool ff_vive_expr_find(uint64_t state, uint64_t spelling, uint64_t unit,
                       uint64_t search, uint64_t *descriptor)
{
    *descriptor = (uintptr_t)av_opt_find(expr_state(state)->target,
                                         (const char *)(uintptr_t)spelling,
                                         (const char *)(uintptr_t)unit, 0, search);
    return true;
}

bool ff_vive_expr_next(uint64_t state, uint64_t previous, uint64_t *descriptor)
{
    *descriptor = (uintptr_t)av_opt_next(expr_state(state)->target,
                                         (const AVOption *)(uintptr_t)previous);
    return true;
}

bool ff_vive_expr_fields(uint64_t descriptor, uint64_t *kind, uint64_t *flags,
                         uint64_t *name, uint64_t *unit)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    *kind = o->type;
    *flags = (unsigned)o->flags;
    *name = (uintptr_t)o->name;
    *unit = (uintptr_t)o->unit;
    return true;
}

bool ff_vive_expr_numbers(uint64_t descriptor, uint64_t *raw, uint64_t *low, uint64_t *high)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    memcpy(raw, &o->default_val, sizeof(*raw));
    *low = av_double2int(o->min);
    *high = av_double2int(o->max);
    return true;
}

bool ff_vive_expr_equal(uint64_t left, uint64_t right, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)left, (const char *)(uintptr_t)right);
    return true;
}

bool ff_vive_expr_binding(uint64_t state, uint64_t index, uint64_t name, uint64_t bits)
{
    ViveOptionExpression *s = expr_state(state);
    s->names[index] = (const char *)(uintptr_t)name;
    s->values[index] = av_int2double(bits);
    return true;
}

bool ff_vive_expr_predefined(uint64_t index, uint64_t *name)
{
    static const char *const names[] = { "default", "max", "min", "none", "all" };
    *name = (uintptr_t)names[index];
    return true;
}

bool ff_vive_expr_evaluate(uint64_t state, uint64_t spelling, uint64_t *status, uint64_t *bits)
{
    ViveOptionExpression *s = expr_state(state);
    double value;
    int ret = av_expr_parse_and_eval(&value, (const char *)(uintptr_t)spelling,
                                    s->names, s->values, NULL, NULL, NULL, NULL, NULL, 0, s->object);
    *status = (uint32_t)ret;
    *bits = av_double2int(value);
    return true;
}

bool ff_vive_expr_old_flags(uint64_t state, uint64_t *value)
{
    *value = *(const unsigned *)expr_state(state)->destination;
    return true;
}

bool ff_vive_expr_write(uint64_t state, uint64_t value, uint64_t den,
                        uint64_t integer, uint64_t *status)
{
    ViveOptionExpression *s = expr_state(state);
    *status = (uint32_t)write_number(s->object, s->option, s->destination,
                                     av_int2double(value), (int32_t)den, (int64_t)integer);
    return true;
}

bool ff_vive_expr_report(uint64_t state, uint64_t event, uint64_t item, uint64_t start)
{
    ViveOptionExpression *s = expr_state(state);
    const AVOption *o = (const AVOption *)(uintptr_t)item;
    switch (event) {
    case 0: av_log(s->object, AV_LOG_WARNING, "The \"%s\" option is deprecated: %s\n", o->name, o->help); break;
    case 1: av_log(s->object, AV_LOG_ERROR, "const_values array too small for %s\n", o->unit); break;
    case 2: av_log(s->object, AV_LOG_ERROR, "Unable to parse \"%s\" option value \"%s\"\n", o->name, s->cursor + start); break;
    }
    return true;
}

bool ff_vive_expr_read_part(uint64_t state, uint64_t option, uint64_t kind, uint64_t flags,
                            uint64_t unit, uint64_t limit, uint64_t window, uint64_t *status, uint64_t *step)
{
    const char *text = expr_state(state)->cursor;
    return vive_ff_opt_expr_part(state, option, kind, flags, unit, limit,
                                 (const uint8_t *)text, av_strnlen(text, window), status, step);
}

bool ff_vive_expr_advance(uint64_t state, uint64_t step, uint64_t *more)
{
    ViveOptionExpression *s = expr_state(state);
    s->cursor += step;
    *more = *s->cursor != 0;
    return true;
}
