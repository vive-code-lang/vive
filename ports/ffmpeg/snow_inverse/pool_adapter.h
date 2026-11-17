/* SPDX-License-Identifier: LGPL-2.1-or-later */
static slice_buffer *vsip_pool(uint64_t h) { return (slice_buffer *)(uintptr_t)h; }

bool vsip_dimensions(uint64_t h, uint64_t base, uint64_t lines, uint64_t count, uint64_t width)
{
    slice_buffer *s = vsip_pool(h);
    s->base_buffer = (IDWTELEM *)(uintptr_t)base;
    s->line_count = lines; s->line_width = width; s->data_count = count;
    return true;
}
bool vsip_map(uint64_t h, uint64_t count)
{
    slice_buffer *s = vsip_pool(h);
    return (s->line = av_calloc(count, sizeof(*s->line))) != NULL;
}
bool vsip_stack(uint64_t h, uint64_t count)
{
    slice_buffer *s = vsip_pool(h);
    return (s->data_stack = av_malloc_array(count, sizeof(*s->data_stack))) != NULL;
}
bool vsip_buffer(uint64_t h, uint64_t i, uint64_t width)
{
    slice_buffer *s = vsip_pool(h);
    return (s->data_stack[i] = av_malloc_array(width, sizeof(IDWTELEM))) != NULL;
}
bool vsip_free_buffer(uint64_t h, uint64_t i) { av_freep(&vsip_pool(h)->data_stack[i]); return true; }
bool vsip_free_table(uint64_t h, uint64_t stack)
{
    slice_buffer *s = vsip_pool(h);
    av_freep(stack ? &s->data_stack : &s->line);
    return true;
}
bool vsip_size(uint64_t h, uint64_t *lines, uint64_t *count, uint64_t *map, uint64_t *stack)
{
    slice_buffer *s = vsip_pool(h);
    *lines = s->line_count; *count = s->data_count; *map = !!s->line; *stack = !!s->data_stack;
    return true;
}
bool vsip_top(uint64_t h, uint64_t *i) { *i = vsip_pool(h)->data_stack_top; return true; }
bool vsip_set_top(uint64_t h, uint64_t i) { vsip_pool(h)->data_stack_top = (int)i; return true; }
static IDWTELEM **vsip_table(uint64_t h, uint64_t stack)
{
    slice_buffer *s = vsip_pool(h);
    return stack ? s->data_stack : s->line;
}
bool vsip_cell(uint64_t h, uint64_t stack, uint64_t i, uint64_t *p)
{
    *p = (uintptr_t)vsip_table(h, stack)[i];
    return true;
}
bool vsip_put_cell(uint64_t h, uint64_t stack, uint64_t i, uint64_t p)
{
    vsip_table(h, stack)[i] = (IDWTELEM *)(uintptr_t)p;
    return true;
}
int ff_slice_buffer_init(slice_buffer *s, int lines, int count, int width, IDWTELEM *base)
{
    uint64_t result;
    return vive_snow_pool_init((uintptr_t)s, (uintptr_t)base, lines, count, width,
                               (uint32_t)AVERROR(ENOMEM), &result) ? (int32_t)result : AVERROR_BUG;
}
IDWTELEM *ff_slice_buffer_load_line(slice_buffer *s, int line)
{
    uint64_t row = 0;
    av_assert0(s->data_stack_top >= 0);
    vive_snow_pool_load((uintptr_t)s, line, &row);
    return (IDWTELEM *)(uintptr_t)row;
}
void ff_slice_buffer_release(slice_buffer *s, int line)
{
    av_assert1(line >= 0 && line < s->line_count);
    av_assert1(s->line[line]);
    vive_snow_pool_release((uintptr_t)s, line);
}
void ff_slice_buffer_flush(slice_buffer *s) { vive_snow_pool_flush((uintptr_t)s); }
void ff_slice_buffer_destroy(slice_buffer *s) { vive_snow_pool_destroy((uintptr_t)s); }
