/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_stack.h>

bool ff_vive_stack_rectangle(uint64_t job, uint64_t input, uint64_t plane, uint64_t *x, uint64_t *y,
                             uint64_t *width, uint64_t *height)
{
    const AVFilterContext *ctx = (void *)(uintptr_t)job;
    const StackContext *s = ctx->priv;
    const StackItem *item = &s->items[input];
    *x = item->x[plane];
    *y = item->y[plane];
    *width = item->linesize[plane];
    *height = item->height[plane];
    return true;
}

bool ff_vive_stack_input(uint64_t job, uint64_t index, uint64_t *width, uint64_t *height)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    *width = ctx->inputs[index]->w;
    *height = ctx->inputs[index]->h;
    return true;
}

bool ff_vive_stack_shape(uint64_t job, uint64_t index, uint64_t w, uint64_t h, uint64_t chroma_h,
                         uint64_t *status)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    StackContext *s = ctx->priv;
    StackItem *item = &s->items[index];
    int format = ctx->inputs[index]->format;
    int ret = av_image_fill_linesizes(item->linesize, format, w);
    if (ret >= 0) {
        item->height[0] = item->height[3] = h;
        item->height[1] = item->height[2] = chroma_h;
    }
    *status = (int64_t)ret;
    return true;
}

static int stack_position(AVFilterContext *ctx, uint64_t index, int x, int y, int chroma_y,
                          int set_x, int set_y)
{
    StackContext *s = ctx->priv;
    StackItem *item = &s->items[index];
    int ret = set_x ? av_image_fill_linesizes(item->x, ctx->inputs[index]->format, x) : 0;
    if (ret >= 0 && set_y) {
        item->y[0] = item->y[3] = y;
        item->y[1] = item->y[2] = chroma_y;
    }
    return ret;
}

bool ff_vive_stack_offset(uint64_t job, uint64_t index, uint64_t x, uint64_t y, uint64_t chroma_y,
                          uint64_t *status)
{
    *status = (int64_t)stack_position((void *)(uintptr_t)job, index, x, y, chroma_y, 1, 1);
    return true;
}

bool ff_vive_stack_place(uint64_t job, uint64_t index, uint64_t w, uint64_t h, uint64_t chroma_h,
                         uint64_t x, uint64_t y, uint64_t chroma_y, uint64_t set_x, uint64_t set_y,
                         uint64_t *status)
{
    ff_vive_stack_shape(job, index, w, h, chroma_h, status);
    if ((int64_t)*status >= 0)
        *status = (int64_t)stack_position((void *)(uintptr_t)job, index, x, y, chroma_y, set_x, set_y);
    return true;
}

bool ff_vive_stack_range(void)
{
    errno = ERANGE;
    return true;
}

/* A decimal conversion that encounters EOF can change the host's errno. */
bool ff_vive_stack_scan_eof(void)
{
    int unused;
    (void)sscanf("", "%d", &unused);
    return true;
}

bool ff_vive_stack_mismatch(uint64_t job, uint64_t reason, uint64_t index, uint64_t found, uint64_t expected)
{
    AVFilterContext *ctx = (void *)(uintptr_t)job;
    const char *const messages[] = {
        "Input %d width %d does not match input 0 width %d.\n",
        "Input %d height %d does not match input 0 height %d.\n",
        "Input %d height %d does not match current row's height %d.\n",
        "Row %d width %d does not match previous row width %d.\n",
    };
    av_log(ctx, AV_LOG_ERROR, messages[reason], (int)index, (int)found, (int)expected);
    return true;
}

static int stack_geometry(AVFilterContext *ctx, int *width, int *height)
{
    StackContext *s = ctx->priv;
    uint64_t w, h, result;
    int mode = s->is_vertical ? 0 : s->is_horizontal ? 1 : 2;
    int rows = s->is_vertical ? s->nb_inputs : s->is_horizontal ? 1 : s->nb_grid_rows;
    int cols = s->is_vertical ? 1 : s->is_horizontal ? s->nb_inputs : s->nb_grid_columns;
    if (rows && cols) {
        if (!vive_stack_grid((uintptr_t)ctx, mode, rows, cols, *width, *height, s->desc->log2_chroma_h,
                             (int64_t)AVERROR(EINVAL), &w, &h, &result))
            return AVERROR(EINVAL);
    } else {
        if (s->fillcolor_enable) {
            int ret = ff_draw_init_from_link(&s->draw, ctx->inputs[0], 0);
            if (ret < 0) {
                av_log(ctx, AV_LOG_ERROR, "Failed to initialize FFDrawContext\n");
                return ret;
            }
            ff_draw_color(&s->draw, &s->color, s->fillcolor);
        }
        if (!vive_stack_layout((uintptr_t)ctx, (uint8_t *)s->layout, strlen(s->layout), s->nb_inputs,
                               s->desc->log2_chroma_h, sizeof(long) * CHAR_BIT,
                               (int64_t)AVERROR(EINVAL), &w, &h, &result))
            return AVERROR(EINVAL);
    }
    if ((int64_t)result < 0)
        return (int)result;
    *width = w;
    *height = h;
    return 0;
}
