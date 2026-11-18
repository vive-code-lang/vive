/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_rows.h>

typedef struct ViveDescriptorRow {
    SwsInternal *c;
    SwsFilterDescriptor *d;
} ViveDescriptorRow;

static av_always_inline ViveDescriptorRow *swd_row(uint64_t handle)
{
    return (ViveDescriptorRow *)(uintptr_t)handle;
}

/* Slice line tables may be biased for a ring. Coordinates stay signed. */
static av_always_inline uint8_t **swd_line(SwsSlice *slice, int plane, int y)
{
    return slice->plane[plane].line + (y - slice->plane[plane].sliceY);
}
