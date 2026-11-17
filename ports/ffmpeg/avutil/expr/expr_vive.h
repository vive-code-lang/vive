/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's opaque C handle owns a packed Surface expression tree and the
 * persistent variable and random-generator state for successive evaluations. */
#include <vive_expr.h>
#include "libavutil/intfloat.h"

typedef double (*VexUnary)(void *, double);
typedef double (*VexBinary)(void *, double, double);

typedef struct {
    const AVClass *class;
    int log_offset;
    void *log_ctx;
    const char *text, *original;
    const char *const *names[3];
    const VexUnary *unary;
    const VexBinary *binary;
    const double *values;
    void *opaque;
} VexContext;

static const AVClass vex_class = {
    .class_name = "Eval",
    .item_name = av_default_item_name,
    .version = LIBAVUTIL_VERSION_INT,
    .log_level_offset_offset = offsetof(VexContext, log_offset),
    .parent_log_context_offset = offsetof(VexContext, log_ctx),
};

struct AVExpr {
    size_t node_bytes;
    uint64_t root;
    uint8_t state[10 * (8 + 32)];
    uint8_t nodes[];
};

bool ff_vex_number(uint64_t handle, uint64_t offset, uint64_t hex, uint64_t *bits, uint64_t *count)
{
    const VexContext *c = (const void *)(uintptr_t)handle;
    const char *start = c->text + offset;
    char *next;
    double v = hex ? (double)strtoul(start, &next, 16) : strtod(start, &next);
    *bits = av_double2int(v);
    *count = next - start;
    return true;
}

bool ff_vex_db_gain(uint64_t bits, uint64_t *result)
{
    *result = av_double2int(ff_exp10(av_int2double(bits)));
    return true;
}

bool ff_vex_candidate(uint64_t handle, uint64_t kind, uint64_t index, uint64_t at,
                      uint64_t *exists, uint64_t *length, uint64_t *prefix)
{
    const VexContext *c = (const void *)(uintptr_t)handle;
    const char *const *names = c->names[kind];
    const char *name = names ? names[index] : NULL;
    *exists = !!name;
    *length = name ? strlen(name) : 0;
    *prefix = name && !strncmp(c->text + at, name, *length);
    return true;
}

bool ff_vex_callback(uint64_t handle, uint64_t kind, uint64_t index, uint64_t *address)
{
    const VexContext *c = (const void *)(uintptr_t)handle;
    *address = kind == 1 ? (uintptr_t)c->unary[index] : (uintptr_t)c->binary[index];
    return true;
}

bool ff_vive_expr_diagnostic(uint64_t handle, uint64_t kind, uint64_t offset)
{
    VexContext *c = (void *)(uintptr_t)handle;
    static const char *const messages[] = {
        NULL, "Undefined constant or missing '(' in '%s'\n", "Missing ')' in '%s'\n",
        "Missing ')' or too many args in '%s'\n", "Unknown function in '%s'\n",
        "Invalid chars '%s' at the end of expression '%s'\n"
    };
    av_log(c, AV_LOG_ERROR, messages[kind], c->text + offset, c->original);
    return true;
}

bool ff_vex_math1(uint64_t op, uint64_t raw, uint64_t *bits)
{
    static double (*const unary[])(double) = {
        sinh, cosh, tanh, sin, cos, tan, atan, asin, acos, exp, log, fabs,
        [27] = floor, [28] = ceil, [29] = trunc, [30] = round, [31] = sqrt
    };
    *bits = av_double2int(unary[op](av_int2double(raw)));
    return true;
}

bool ff_vex_math2(uint64_t op, uint64_t a, uint64_t b, uint64_t *result)
{
    static double (*const binary[])(double, double) = { [18] = pow, [34] = hypot, [43] = atan2 };
    *result = av_double2int(binary[op](av_int2double(a), av_int2double(b)));
    return true;
}

/* These casts follow the FFmpeg build's C long width and unsigned convention.
 * Keep the operations separate so converting a signed input cannot execute
 * the unsigned conversion and raise its exceptions. */
bool ff_vex_long(uint64_t raw, uint64_t *result)
{
    *result = (long)av_int2double(raw);
    return true;
}

bool ff_vex_seed_word(uint64_t raw, uint64_t *result)
{
    double value = av_int2double(raw);
    *result = isnan(value) ? 0 : value;
    return true;
}

bool ff_vex_clock(uint64_t *micros)
{
    *micros = av_gettime();
    return true;
}

bool ff_vex_constant(uint64_t handle, uint64_t index, uint64_t *bits)
{
    const VexContext *c = (const void *)(uintptr_t)handle;
    *bits = av_double2int(c->values[index]);
    return true;
}

bool ff_vex_invoke(uint64_t handle, uint64_t address, uint64_t arity, uint64_t a, uint64_t b, uint64_t *bits)
{
    const VexContext *c = (const void *)(uintptr_t)handle;
    double x = av_int2double(a);
    double value = arity == 1 ? ((VexUnary)(uintptr_t)address)(c->opaque, x)
                              : ((VexBinary)(uintptr_t)address)(c->opaque, x, av_int2double(b));
    *bits = av_double2int(value);
    return true;
}

bool ff_vex_print(uint64_t handle, uint64_t level, uint64_t value)
{
    av_log((void *)(uintptr_t)handle, (int)level, "%f\n", av_int2double(value));
    return true;
}

double av_strtod(const char *text, char **tail)
{
    VexContext context = { .text = text };
    uint64_t bits, next;
    av_assert0(vive_expr_number((const uint8_t *)text, strlen(text) + 1, 0, (uintptr_t)&context, &bits, &next));
    if (tail)
        *tail = (char *)text + next;
    return av_int2double(bits);
}

int av_expr_parse(AVExpr **output, const char *original, const char *const *const_names,
                  const char *const *func1_names, VexUnary const *funcs1,
                  const char *const *func2_names, VexBinary const *funcs2,
                  int log_offset, void *log_ctx)
{
    size_t n = strlen(original) + 1;
    uint8_t *text = av_malloc(n);
    uint64_t used, records, root, code, offset, diagnostic;
    uint8_t work[64] = { 0 };
    AVExpr *e = NULL;
    VexContext ctx = {
        .class = &vex_class, .log_offset = log_offset, .log_ctx = log_ctx,
        .original = original, .text = (const char *)text,
        .names = { const_names, func1_names, func2_names }, .unary = funcs1, .binary = funcs2,
    };
    int status = AVERROR(ENOMEM);
    if (!text)
        return status;
    av_assert0(vive_expr_compact((const uint8_t *)original, n, text, n, &used, &records));
    if (records > (SIZE_MAX - sizeof(*e)) / 40 - 1)
        goto release;
    size_t node_bytes = 40 * (records + 1);
    e = av_mallocz(sizeof(*e) + node_bytes);
    if (!e)
        goto release;
    av_assert0(vive_expr_parse(text, used, e->nodes, node_bytes, work, sizeof(work),
                               (uintptr_t)&ctx, &root, &code, &offset, &diagnostic));
    status = (int)code;
    if (!status) {
        e->root = root;
        e->node_bytes = node_bytes;
        *output = e;
        e = NULL;
    }
release:
    av_free(e);
    av_free(text);
    return status;
}

void av_expr_free(AVExpr *e)
{
    av_free(e);
}

double av_expr_eval(AVExpr *e, const double *values, void *opaque)
{
    uint64_t result;
    VexContext ctx = { .class = &vex_class, .values = values, .opaque = opaque };
    av_assert0(vive_expr_evaluate(e->nodes, e->node_bytes, e->state, sizeof(e->state),
                                  e->root, (uintptr_t)&ctx, &result));
    return av_int2double(result);
}

static int vex_count(AVExpr *e, unsigned *counts, int size, unsigned kind)
{
    _Static_assert(sizeof(*counts) == 4, "unsigned is FFmpeg's 32-bit occurrence counter");
    if (!e || !counts || !size)
        return AVERROR(EINVAL);
    if (size > 0)
        av_assert0(vive_expr_count(e->nodes, e->node_bytes, (uint8_t *)counts, (size_t)size * 4,
                                   e->root, kind, size, HAVE_BIGENDIAN));
    return 0;
}

int av_expr_count_vars(AVExpr *e, unsigned *counts, int size)
{
    return vex_count(e, counts, size, 1);
}

int av_expr_count_func(AVExpr *e, unsigned *counts, int size, int arg)
{
    static const unsigned char kinds[] = { 1, 3, 4 };
    if ((unsigned)arg >= FF_ARRAY_ELEMS(kinds))
        return AVERROR(EINVAL);
    return vex_count(e, counts, size, kinds[arg]);
}

int av_expr_parse_and_eval(double *d, const char *s, const char *const *const_names,
                           const double *const_values, const char *const *func1_names,
                           VexUnary const *funcs1, const char *const *func2_names, VexBinary const *funcs2,
                           void *opaque, int log_offset, void *log_ctx)
{
    AVExpr *e;
    int code = av_expr_parse(&e, s, const_names, func1_names, funcs1, func2_names, funcs2, log_offset, log_ctx);
    if (code < 0) {
        *d = NAN;
        return code;
    }
    *d = av_expr_eval(e, const_values, opaque);
    av_expr_free(e);
    return isnan(*d) ? AVERROR(EINVAL) : 0;
}
