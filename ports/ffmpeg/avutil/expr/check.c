/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavutil/eval.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"

typedef struct { unsigned calls, nested; AVExpr *owner; const double *values; } Trace;

static double step(void *opaque, double x)
{
    Trace *trace = opaque;
    return x + ++trace->calls;
}

static double pair(void *opaque, double x, double y)
{
    Trace *trace = opaque;
    ++trace->calls;
    return 3*x - 2*y;
}

static double again(void *opaque, double x)
{
    Trace *trace = opaque;
    if (!trace->owner || trace->nested)
        return x;
    trace->nested = 1;
    double inner = av_expr_eval(trace->owner, trace->values, trace);
    trace->nested = 0;
    ++trace->calls;
    return inner;
}

static double changed(void *opaque, double x)
{
    return x + 999;
}

static void diagnostics(void *ctx, int level, const char *fmt, va_list args)
{
    (void)ctx;
    printf("log %d ", level);
    vprintf(fmt, args);
}

static void counts(AVExpr *e)
{
    unsigned c[] = { 3, 5, 7, 11, 13, 17 };
    int status = av_expr_count_vars(e, c, 4);
    printf("vars %d %u %u %u %u\n", status, c[0], c[1], c[2], c[3]);
    for (int arity = 0; arity < 3; ++arity) {
        status = av_expr_count_func(e, c, 4, arity);
        printf("func%d %d %u %u %u %u\n", arity, status, c[0], c[1], c[2], c[3]);
    }
    printf("limit %d %d %u %u\n", av_expr_count_vars(e,c,-1), av_expr_count_vars(e,c,0), c[4], c[5]);
}

int main(void)
{
    char *line = NULL;
    size_t capacity = 0;
    const char *const variables[] = { "x", "PI", "$arg!", "other", NULL };
    const char *const empty_name[] = { "", NULL };
    const char *const unary_names[] = { "tap", "sin", "_p", "again", NULL };
    const char *const binary_names[] = { "pair", "tap2", NULL };
    const double values[] = { -2.5, 9.25, 7.75, 0.0 };
    av_log_set_callback(diagnostics);
    while (getline(&line, &capacity, stdin) >= 0) {
        line[strcspn(line, "\n")] = 0;
        const char *s = line + 2;
        printf("case %s\n", line);
        if (line[0] == 'n') {
            char *end;
            double d = av_strtod(s, &end);
            printf("number %016"PRIx64" %td\n", av_double2int(d), end - s);
            continue;
        }
        double (*unary[])(void *, double) = { step, changed, changed, again };
        double (*binary[])(void *, double, double) = { pair, pair };
        AVExpr *e = (void *)(uintptr_t)1;
        Trace trace = { .values = values };
        const char *const *names = line[0] == 'c' ? empty_name : variables;
        int status = av_expr_parse(&e, s, names, unary_names, unary, binary_names, binary, 0, NULL);
        printf("parse %d %u\n", status, e != (void *)(uintptr_t)1);
        if (status >= 0) {
            counts(e);
            trace.owner = e;
            /* AVExpr captures the public function entries at parse time. */
            unary[0] = changed;
            for (int i = 0; i < 3; ++i) {
                double d = av_expr_eval(e, values, &trace);
                printf("eval %016"PRIx64" %u\n", av_double2int(d), trace.calls);
            }
            unary[0] = step;
            av_expr_free(e);
        }
        double result = 42;
        trace.owner = NULL;
        trace.calls = 0;
        status = av_expr_parse_and_eval(&result, s, names, values, unary_names, unary,
                                        binary_names, binary, &trace, 0, NULL);
        printf("once %d %016"PRIx64" %u\n", status, av_double2int(result), trace.calls);
        av_expr_free(NULL);
    }
    free(line);
    return ferror(stdin) || ferror(stdout);
}
