/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_stack.h"

bool ff_vive_stack_color(uint64_t job, uint64_t *parsed)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    StackContext *s = ctx->priv;
    *parsed = av_parse_color(s->fillcolor, s->fillcolor_str, -1, ctx) >= 0;
    return true;
}

bool ff_vive_stack_rate(uint64_t job, uint64_t i, uint64_t *num, uint64_t *den)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    const AVRational rate = ff_filter_link(ctx->inputs[i])->frame_rate;
    *num = (int64_t)rate.num;
    *den = (int64_t)rate.den;
    return true;
}

static int configure_stack_options(AVFilterContext *ctx)
{
    StackContext *s = ctx->priv;
    const char *name = ctx->filter->name;
    const char *fill = s->fillcolor_str ? s->fillcolor_str : "";
    uint64_t v, h, rows, cols, count, filled, problem;
    if (!vive_stack_options((uintptr_t)ctx, (const uint8_t *)name, strlen(name),
                            (const uint8_t *)fill, strlen(fill), !!s->layout,
                            s->nb_grid_rows, s->nb_grid_columns, s->nb_inputs,
                            &v, &h, &rows, &cols, &count, &filled, &problem))
        return AVERROR_BUG;
    s->is_vertical = v;
    s->is_horizontal = h;
    s->nb_grid_rows = rows;
    s->nb_grid_columns = cols;
    s->nb_inputs = count;
    s->fillcolor_enable = filled;
    if (problem == 3)
        return AVERROR(ENOMEM);
    if (problem) {
        static const char *const error[] = {
            "Both layout and grid were specified. Only one is allowed.\n",
            "No layout or grid specified.\n",
        };
        av_log(ctx, AV_LOG_ERROR, "%s", error[problem-1]);
        return AVERROR(EINVAL);
    }
    return 0;
}
