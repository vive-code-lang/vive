/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_HOST_H
#define VIVE_AV1_SYNTAX_HOST_H
#include "av1_syntax_api.h"

typedef struct AV1SyntaxJob {
    CodedBitstreamContext *ctx;
    void *record;
    GetBitContext *gb;
    PutBitContext *pb;
    int error;
    void *aux;
    AVBufferRef *buffer;
} AV1SyntaxJob;

/* The C member type supplies its native offset, storage and sign. Each
 * descriptor retains the exact spelling and subscript count used by CBS. */
typedef struct AV1SyntaxMember {
    const char *name;
    size_t offset, size, stride;
    unsigned rank, indirect, signed_value;
} AV1SyntaxMember;
#define AV1_SIGN(x) _Generic((x), signed char: 1, short: 1, int: 1, long: 1, long long: 1, default: 0)
#define AV1_FIELD0(id,t,m,n) [id] = { n, offsetof(t,m), sizeof(((t*)0)->m), 0, 0, 0, AV1_SIGN(((t*)0)->m) },
#define AV1_FIELD1(id,t,m,n) [id] = { n, offsetof(t,m), sizeof(((t*)0)->m[0]), sizeof(((t*)0)->m[0]), 1, 0, AV1_SIGN(((t*)0)->m[0]) },
#define AV1_FIELD2(id,t,m,n) [id] = { n, offsetof(t,m), sizeof(((t*)0)->m[0][0]), sizeof(((t*)0)->m[0]), 2, 0, AV1_SIGN(((t*)0)->m[0][0]) },
#define AV1_POINTER(id,t,m,n) [id] = { n, offsetof(t,m), sizeof(((t*)0)->m[0]), sizeof(((t*)0)->m[0]), 1, 1, AV1_SIGN(((t*)0)->m[0]) },
static const AV1SyntaxMember av1_syntax_members[] = {
#include "av1_syntax_members.inc"
#include "av1_syntax_controls_members.inc"
#include "av1_syntax_frame_members.inc"
#include "av1_syntax_tiles_members.inc"
#include "av1_syntax_metadata_members.inc"
};
#undef AV1_FIELD0
#undef AV1_FIELD1
#undef AV1_FIELD2
#undef AV1_POINTER
#undef AV1_SIGN

static void *av1_syntax_member(AV1SyntaxJob *job, const AV1SyntaxMember *m, size_t row, size_t col)
{
    uint8_t *base = (uint8_t *)job->record + m->offset;
    if (m->indirect)
        memcpy(&base, base, sizeof(void *));
    return base + row * m->stride + col * m->size;
}

static uint64_t av1_syntax_load(const void *p, size_t size, int sign)
{
    if (size == 1) {
        uint8_t n; memcpy(&n, p, 1); return sign ? (uint64_t)(int8_t)n : n;
    }
    if (size == 2) {
        uint16_t n; memcpy(&n, p, 2); return sign ? (uint64_t)(int16_t)n : n;
    }
    if (size == 4) {
        uint32_t n; memcpy(&n, p, 4); return sign ? (uint64_t)(int32_t)n : n;
    }
    uint64_t n; memcpy(&n, p, 8); return n;
}

static void av1_syntax_store(void *p, size_t size, uint64_t n)
{
    if (size == 1) { uint8_t v = n; memcpy(p, &v, 1); }
    else if (size == 2) { uint16_t v = n; memcpy(p, &v, 2); }
    else if (size == 4) { uint32_t v = n; memcpy(p, &v, 4); }
    else memcpy(p, &n, 8);
}

static bool av1_syntax_status(AV1SyntaxJob *job, int error)
{
    if (error >= 0) return true;
    job->error = error;
    return false;
}

bool AV1_SYNTAX_GET(uint64_t handle, uint64_t id, uint64_t row, uint64_t col, uint64_t *out)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const AV1SyntaxMember *m = &av1_syntax_members[id];
    *out = av1_syntax_load(av1_syntax_member(j, m, row, col), m->size, m->signed_value);
    return true;
}

bool AV1_SYNTAX_SET(uint64_t handle, uint64_t id, uint64_t value, uint64_t row, uint64_t col)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const AV1SyntaxMember *m = &av1_syntax_members[id];
    av1_syntax_store(av1_syntax_member(j, m, row, col), m->size, value);
    return true;
}

bool AV1_SYNTAX_INFER(uint64_t handle, uint64_t id, uint64_t value, uint64_t row, uint64_t col)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    if (j->gb)
        return AV1_SYNTAX_SET(handle, id, value, row, col);
    uint64_t actual;
    AV1_SYNTAX_GET(handle, id, row, col, &actual);
    if (actual != value) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: "
               "%" PRId64 ", but should be %" PRId64 ".\n", av1_syntax_members[id].name,
               (int64_t)actual, (int64_t)value);
        return av1_syntax_status(j, AVERROR_INVALIDDATA);
    }
    return true;
}

bool AV1_SYNTAX_WIRE(uint64_t handle, uint64_t id, uint64_t coding, uint64_t width,
                    uint64_t lo, uint64_t hi, uint64_t row, uint64_t col, uint64_t *out)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const AV1SyntaxMember *m = &av1_syntax_members[id];
    void *p = av1_syntax_member(j, m, row, col);
    int indices[] = {m->rank, row, col};
    const int *subs = m->rank ? indices : NULL;
    uint64_t value = 0;
    int err;
    if (j->gb) {
        uint32_t u = 0;
        int32_t s = 0;
        switch (coding) {
        case 0: err = CBS_FUNC(read_simple_unsigned)(j->ctx, j->gb, width, m->name, &u); break;
        case 1: err = CBS_FUNC(read_unsigned)(j->ctx, j->gb, width, m->name, subs, &u, lo, hi); break;
        case 2: err = CBS_FUNC(read_signed)(j->ctx, j->gb, width, m->name, subs, &s, MIN_INT_BITS(width), MAX_INT_BITS(width)); break;
        case 3: err = cbs_av1_read_uvlc(j->ctx, j->gb, m->name, &u, lo, hi); break;
        case 4: err = cbs_av1_read_leb128(j->ctx, j->gb, m->name, &value); break;
        case 5: err = cbs_av1_read_ns(j->ctx, j->gb, width, m->name, subs, &u); break;
        case 6: err = cbs_av1_read_increment(j->ctx, j->gb, lo, hi, m->name, &u); break;
        default: err = cbs_av1_read_subexp(j->ctx, j->gb, width, m->name, subs, &u); break;
        }
        if (!av1_syntax_status(j, err)) return false;
        if (coding != 4) value = coding == 2 ? (uint64_t)s : u;
        av1_syntax_store(p, m->size, value);
    } else {
#if CBS_WRITE
        value = av1_syntax_load(p, m->size, m->signed_value);
        switch (coding) {
        case 0: err = CBS_FUNC(write_simple_unsigned)(j->ctx, j->pb, width, m->name, value); break;
        case 1: err = CBS_FUNC(write_unsigned)(j->ctx, j->pb, width, m->name, subs, value, lo, hi); break;
        case 2: err = CBS_FUNC(write_signed)(j->ctx, j->pb, width, m->name, subs, value, MIN_INT_BITS(width), MAX_INT_BITS(width)); break;
        case 3: err = cbs_av1_write_uvlc(j->ctx, j->pb, m->name, value, lo, hi); break;
        case 4: err = cbs_av1_write_leb128(j->ctx, j->pb, m->name, value, 0); break;
        case 5: err = cbs_av1_write_ns(j->ctx, j->pb, width, m->name, subs, value); break;
        case 6: err = cbs_av1_write_increment(j->ctx, j->pb, lo, hi, m->name, value); break;
        default: err = cbs_av1_write_subexp(j->ctx, j->pb, width, m->name, subs, value); break;
        }
        if (!av1_syntax_status(j, err)) return false;
#else
        return false;
#endif
    }
    *out = av1_syntax_load(p, m->size, m->signed_value);
    return true;
}

bool AV1_SYNTAX_FIXED(uint64_t handle, uint64_t id, uint64_t width, uint64_t value)
{
    AV1SyntaxJob *j = (void *)(uintptr_t)handle;
    const char *name = av1_syntax_members[id].name;
    if (j->gb) {
        uint32_t u;
        return av1_syntax_status(j, CBS_FUNC(read_unsigned)(j->ctx, j->gb, width, name, NULL, &u, value, value));
    }
#if CBS_WRITE
    return av1_syntax_status(j, CBS_FUNC(write_unsigned)(j->ctx, j->pb, width, name, NULL, value, value, value));
#else
    return false;
#endif
}
#include "av1_syntax_spelling_host.h"
#include "av1_syntax_controls_host.h"
#include "av1_syntax_frame_host.h"
#include "av1_syntax_tiles_host.h"
#include "av1_syntax_metadata_host.h"
#endif
