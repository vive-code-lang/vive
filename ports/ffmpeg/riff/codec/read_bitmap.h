/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "abi.h"

typedef struct RiffBitmapInput {
    AVIOContext *pb;
    AVStream *st;
    uint32_t *size;
} RiffBitmapInput;

static RiffBitmapInput *rb_input(uint64_t job) { return (RiffBitmapInput *)(uintptr_t)job; }

bool ff_vive_rb_read16(uint64_t job, uint64_t *value) { *value = avio_rl16(rb_input(job)->pb); return true; }
bool ff_vive_rb_read32(uint64_t job, uint64_t *value) { *value = avio_rl32(rb_input(job)->pb); return true; }

bool ff_vive_rb_set_size(uint64_t job, uint64_t value)
{
    *rb_input(job)->size = value;
    return true;
}

bool ff_vive_rb_set_width(uint64_t job, uint64_t value)
{
    rb_input(job)->st->codecpar->width = value;
    return true;
}

bool ff_vive_rb_set_height(uint64_t job, uint64_t value)
{
    rb_input(job)->st->codecpar->height = (int32_t)value;
    return true;
}

bool ff_vive_rb_set_depth(uint64_t job, uint64_t value)
{
    rb_input(job)->st->codecpar->bits_per_coded_sample = value;
    return true;
}

int ff_get_bmp_header(AVIOContext *pb, AVStream *st, uint32_t *size)
{
    RiffBitmapInput input = { pb, st, size };
    uint64_t value;
    return vive_riff_bitmap_read((uintptr_t)&input, !!size, &value) ? (int)value : AVERROR_INVALIDDATA;
}
