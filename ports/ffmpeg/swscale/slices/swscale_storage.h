/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_slices.h>

static SwsSlice *slice_handle(uint64_t handle)
{
    return (SwsSlice *)(uintptr_t)handle;
}

bool ff_vive_sws_table_config(uint64_t handle, uint64_t fmt, uint64_t hsub, uint64_t vsub, uint64_t ring)
{
    SwsSlice *s = slice_handle(handle);
    s->fmt = fmt;
    s->h_chr_sub_sample = hsub;
    s->v_chr_sub_sample = vsub;
    s->is_ring = ring;
    s->should_free_lines = 0;
    return true;
}

bool ff_vive_sws_table_new(uint64_t handle, uint64_t plane, uint64_t count, uint64_t capacity,
                           uint64_t mirror, uint64_t *ok)
{
    SwsPlane *p = &slice_handle(handle)->plane[plane];
    p->line = av_calloc(count, sizeof(*p->line));
    *ok = p->line != NULL;
    if (*ok) {
        p->tmp = slice_handle(handle)->is_ring ? p->line + mirror : NULL;
        p->available_lines = capacity;
        p->sliceY = p->sliceH = 0;
    }
    return true;
}

bool ff_vive_sws_storage_begin(uint64_t handle, uint64_t width)
{
    SwsSlice *s = slice_handle(handle);
    s->should_free_lines = 1;
    s->width = width;
    return true;
}

bool ff_vive_sws_slice_info(uint64_t handle, uint64_t *ring, uint64_t *owned)
{
    SwsSlice *s = slice_handle(handle);
    *ring = s->is_ring;
    *owned = s->should_free_lines;
    return true;
}

bool ff_vive_sws_line_count(uint64_t handle, uint64_t plane, uint64_t *n)
{
    *n = slice_handle(handle)->plane[plane].available_lines;
    return true;
}

bool ff_vive_sws_new_block(uint64_t size, uint64_t *address)
{
    *address = (uintptr_t)av_mallocz(size);
    return true;
}

bool ff_vive_sws_put_pointer(uint64_t handle, uint64_t plane, uint64_t index,
                             uint64_t address, uint64_t offset)
{
    uint8_t *base = (uint8_t *)(uintptr_t)address;
    slice_handle(handle)->plane[plane].line[index] = base ? base + offset : NULL;
    return true;
}

bool ff_vive_sws_free_pointer(uint64_t handle, uint64_t plane, uint64_t index)
{
    av_freep(&slice_handle(handle)->plane[plane].line[index]);
    return true;
}

bool ff_vive_sws_clear_table(uint64_t handle, uint64_t plane, uint64_t count)
{
    uint8_t **rows = slice_handle(handle)->plane[plane].line;
    memset(rows, 0, count * sizeof(*rows));
    return true;
}

bool ff_vive_sws_storage_disown(uint64_t handle)
{
    slice_handle(handle)->should_free_lines = 0;
    return true;
}

bool ff_vive_sws_free_table(uint64_t handle, uint64_t plane)
{
    SwsPlane *p = &slice_handle(handle)->plane[plane];
    av_freep(&p->line);
    p->tmp = NULL;
    return true;
}
