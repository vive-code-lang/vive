/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* libavutil/bprint.c, Copyright (c) 2012 Nicolas George. */
#include "vive_av_bprint.h"
#include "vive_bprint_overlap.h"

static AVBPrint *bp_buffer_ptr(uint64_t job) { return (AVBPrint *)(uintptr_t)job; }
static size_t bp_inline_size(void) { return sizeof(AVBPrint) - offsetof(AVBPrint, reserved_internal_buffer); }

typedef struct BPHold {
    char *original, *retained;
} BPHold;

static BPHold bp_hold_begin(AVBPrint *b)
{
    return (BPHold){ .original = b->str == b->reserved_internal_buffer ? NULL : b->str };
}

static void bp_hold_end(BPHold *hold)
{
    av_free(hold->retained);
}

typedef struct BPInput {
    const uint8_t *data;
    const AVBPrint *moving;
    size_t offset, length;
    bool live;
} BPInput;

static bool bp_intersects(uintptr_t a, size_t n, uintptr_t b, size_t m)
{
    return n && m && (a >= b ? a - b < m : b - a < n);
}

static BPInput bp_input(const AVBPrint *b, const void *p, size_t n)
{
    uintptr_t a = (uintptr_t)p, base = (uintptr_t)b->str;
    BPInput v = { .data = p, .length = n };
    v.live = p && (bp_intersects(a, n, (uintptr_t)b, sizeof(*b)) ||
                   bp_intersects(a, n, base, b->size));
    if (v.live && b->str != b->reserved_internal_buffer && a >= base && a - base < b->size) {
        v.moving = b;
        v.offset = a - base;
    }
    return v;
}

static const uint8_t *bp_resolve(const BPInput *v)
{
    return v->moving ? (const uint8_t *)v->moving->str + v->offset : v->data;
}

bool ff_vive_bp_state(uint64_t job, uint64_t *len, uint64_t *size, uint64_t *maximum,
                      uint64_t *allocated)
{
    AVBPrint *b = bp_buffer_ptr(job);
    *len = b->len;
    *size = b->size;
    *maximum = b->size_max;
    *allocated = b->str != b->reserved_internal_buffer;
    return true;
}

bool ff_vive_bp_begin(uint64_t job, uint64_t storage, uint64_t size, uint64_t maximum)
{
    AVBPrint *b = bp_buffer_ptr(job);
    b->str = (char *)(uintptr_t)storage;
    b->str[0] = 0;
    b->len = 0;
    b->size = size;
    b->size_max = maximum;
    return true;
}

bool ff_vive_bp_resize(uint64_t job, uint64_t size, uint64_t held)
{
    AVBPrint *b = bp_buffer_ptr(job);
    BPHold *hold = (BPHold *)(uintptr_t)held;
    char *old = b->str == b->reserved_internal_buffer ? NULL : b->str;
    bool retain = old && hold && old == hold->original;
    char *next = av_realloc(retain ? NULL : old, size);
    if (!next)
        return false;
    if (!old || retain) {
        size_t copy = retain ? b->size : b->len + 1;
        vive_bp_copy_span((uint8_t *)b->str, copy, (uint8_t *)next, copy);
        if (retain)
            hold->retained = old;
    }
    b->str = next;
    b->size = size;
    return true;
}

bool ff_vive_bp_set_length(uint64_t job, uint64_t len)
{
    bp_buffer_ptr(job)->len = len;
    return true;
}

bool ff_vive_bp_set_size(uint64_t job, uint64_t size)
{
    bp_buffer_ptr(job)->size = size;
    return true;
}

bool ff_vive_bp_store_byte(uint64_t job, uint64_t at, uint64_t value)
{
    bp_buffer_ptr(job)->str[at] = value;
    return true;
}

bool ff_vive_bp_fill_at(uint64_t job, uint64_t at, uint64_t value, uint64_t count)
{
    return vive_bp_fill_span((uint8_t *)bp_buffer_ptr(job)->str + at, count, value);
}

bool ff_vive_bp_copy_at(uint64_t job, uint64_t at, const uint8_t *src, size_t count)
{
    return vive_bp_copy_span(src, count, (uint8_t *)bp_buffer_ptr(job)->str + at, count);
}

bool ff_vive_bp_copy_live(uint64_t job, uint64_t at, uint64_t live, uint64_t count)
{
    const uint8_t *src = bp_resolve((const BPInput *)(uintptr_t)live);
    uint8_t *dst = (uint8_t *)bp_buffer_ptr(job)->str + at;
    FFViveOverlapView v = ff_vive_overlap_view(src, count, dst, count);
    if (!v.shared)
        return vive_bp_copy_span(src, count, dst, count);
    return vive_bp_move_span(v.prefix, v.before, v.suffix, v.after, dst, count,
                             v.middle, v.shared, (uintptr_t)dst > (uintptr_t)src);
}

bool ff_vive_bp_detach(uint64_t job, uint64_t *storage)
{
    AVBPrint *b = bp_buffer_ptr(job);
    *storage = (uintptr_t)b->str;
    b->str = NULL;
    return true;
}

bool ff_vive_bp_realloc(uint64_t storage, uint64_t size, uint64_t *next)
{
    *next = (uintptr_t)av_realloc((void *)(uintptr_t)storage, size);
    return true;
}

bool ff_vive_bp_dup(uint64_t job, uint64_t size, uint64_t *storage)
{
    *storage = (uintptr_t)av_memdup(bp_buffer_ptr(job)->str, size);
    return true;
}

bool ff_vive_bp_free(uint64_t job)
{
    av_freep(&bp_buffer_ptr(job)->str);
    return true;
}

bool ff_vive_bp_cbyte(uint64_t string, uint64_t at, uint64_t *value)
{
    *value = bp_resolve((const BPInput *)(uintptr_t)string)[at];
    return true;
}

void av_bprint_init(AVBPrint *b, unsigned initial, unsigned maximum)
{
    vive_bp_init((uintptr_t)b, (uintptr_t)b->reserved_internal_buffer, bp_inline_size(),
                 0, initial, maximum);
}

void av_bprint_init_for_buffer(AVBPrint *b, char *buffer, unsigned size)
{
    vive_bp_init((uintptr_t)b, (uintptr_t)b->reserved_internal_buffer, bp_inline_size(),
                 (uintptr_t)buffer, size, 0);
}

void av_bprint_chars(AVBPrint *b, char c, unsigned n)
{
    vive_bp_chars((uintptr_t)b, (unsigned char)c, n);
}

void av_bprint_append_data(AVBPrint *b, const char *data, unsigned n)
{
    BPInput in = bp_input(b, data, data ? n : 0);
    vive_bp_append((uintptr_t)b, in.live ? NULL : in.data, in.live ? 0 : in.length, n,
                   in.live ? (uintptr_t)&in : 0);
}

void av_bprint_get_buffer(AVBPrint *b, unsigned n, unsigned char **mem, unsigned *actual)
{
    uint64_t room;
    vive_bp_buffer((uintptr_t)b, n, &room);
    *actual = room;
    *mem = room ? (uint8_t *)b->str + b->len : NULL;
}

void av_bprint_clear(AVBPrint *b)
{
    vive_bp_clear((uintptr_t)b);
}

int av_bprint_finalize(AVBPrint *b, char **ret_str)
{
    uint64_t storage, status;
    vive_bp_finish((uintptr_t)b, ret_str != NULL, AVERROR(ENOMEM), &storage, &status);
    if (ret_str)
        *ret_str = (char *)(uintptr_t)storage;
    return (int)status;
}

void av_bprint_escape(AVBPrint *b, const char *src, const char *specials, enum AVEscapeMode mode, int flags)
{
    size_t n = strlen(src), k = specials ? strlen(specials) : 0;
    BPInput in = bp_input(b, src, n + 1), set = bp_input(b, specials, k + 1);
    vive_bp_escape((uintptr_t)b, in.live ? NULL : in.data, in.live ? 0 : n,
                   set.live ? NULL : set.data, set.live ? 0 : k,
                   in.live ? (uintptr_t)&in : 0, set.live ? (uintptr_t)&set : 0, mode, flags);
}

int av_escape(char **dst, const char *src, const char *specials, enum AVEscapeMode mode, int flags)
{
    AVBPrint b;
    uint64_t storage, status, publish;
    vive_bp_escape_string((uintptr_t)&b, (uintptr_t)b.reserved_internal_buffer, bp_inline_size(),
                          (const uint8_t *)src, strlen(src), (const uint8_t *)specials,
                          specials ? strlen(specials) : 0, mode, flags, AVERROR(ENOMEM),
                          &storage, &status, &publish);
    if (publish)
        *dst = (char *)(uintptr_t)storage;
    return (int)status;
}

#include "bprint_format_adapter.h"
