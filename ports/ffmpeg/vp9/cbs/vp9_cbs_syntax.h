/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_cbs.h"
#include "libavutil/intreadwrite.h"

typedef struct VP9SyntaxJob {
    CodedBitstreamContext *ctx;
    void *raw;
    GetBitContext *gb;
    PutBitContext *pb;
    int error;
} VP9SyntaxJob;

typedef struct VP9Member {
    uint16_t offset, outer, inner;
    uint8_t width, rank, state, sign;
    const char *name, *coded_name, *value_name;
} VP9Member;

#define VP9_MEMBER0(id,T,priv,n,sg,...) [id] = { offsetof(T,n), 0, 0, sizeof(((T*)0)->n), 0, priv, sg, __VA_ARGS__ },
#define VP9_MEMBER1(id,T,priv,n,sg,...) [id] = { offsetof(T,n), sizeof(((T*)0)->n[0]), 0, sizeof(((T*)0)->n[0]), 1, priv, sg, __VA_ARGS__ },
#define VP9_MEMBER2(id,T,priv,n,sg,...) [id] = { offsetof(T,n), sizeof(((T*)0)->n[0]), sizeof(((T*)0)->n[0][0]), sizeof(((T*)0)->n[0][0]), 2, priv, sg, __VA_ARGS__ },
#define VP9_FRAME0(id,...) VP9_MEMBER0(id,VP9RawFrameHeader,0,__VA_ARGS__)
#define VP9_FRAME1(id,...) VP9_MEMBER1(id,VP9RawFrameHeader,0,__VA_ARGS__)
#define VP9_FRAME2(id,...) VP9_MEMBER2(id,VP9RawFrameHeader,0,__VA_ARGS__)
#define VP9_INDEX0(id,...) VP9_MEMBER0(id,VP9RawSuperframeIndex,0,__VA_ARGS__)
#define VP9_INDEX1(id,...) VP9_MEMBER1(id,VP9RawSuperframeIndex,0,__VA_ARGS__)
#define VP9_STATE0(id,...) VP9_MEMBER0(id,CodedBitstreamVP9Context,1,__VA_ARGS__)
#define VP9_STATE1(id,...) VP9_MEMBER1(id,CodedBitstreamVP9Context,1,__VA_ARGS__)
#define VP9_STATE2(id,...) VP9_MEMBER2(id,CodedBitstreamVP9Context,1,__VA_ARGS__)
#define VP9_REFERENCE(id,n) [id] = { offsetof(CodedBitstreamVP9Context,ref[0].n), sizeof(VP9ReferenceFrameState), 0, sizeof(int), 1, 1, 1, #n },
#define VP9_LITERAL(id,str) [id] = { .name = str },
static const VP9Member vp9_members[] = {
#include "vp9_cbs_members.inc"
};
#undef VP9_LITERAL
#undef VP9_REFERENCE
#undef VP9_STATE2
#undef VP9_STATE1
#undef VP9_STATE0
#undef VP9_INDEX1
#undef VP9_INDEX0
#undef VP9_FRAME2
#undef VP9_FRAME1
#undef VP9_FRAME0
#undef VP9_MEMBER2
#undef VP9_MEMBER1
#undef VP9_MEMBER0

static uint64_t vp9_member_load(const uint8_t *p, const VP9Member *m)
{
    if (m->width == 1) return m->sign ? (uint64_t)(int64_t)(int8_t)*p : *p;
    if (m->width == 2) return m->sign ? (uint64_t)(int64_t)(int16_t)AV_RN16(p) : AV_RN16(p);
    return m->sign ? (uint64_t)(int64_t)(int32_t)AV_RN32(p) : AV_RN32(p);
}

static void vp9_member_store(uint8_t *p, const VP9Member *m, uint64_t value)
{
    if (m->width == 1) *p = value;
    else if (m->width == 2) AV_WN16(p, value);
    else AV_WN32(p, value);
}

bool ff_vive_vp9_cbs_bits(uint64_t handle, uint64_t width, uint64_t written, uint64_t *value)
{
    VP9SyntaxJob *j = (VP9SyntaxJob *)(uintptr_t)handle;
    if (j->gb) {
        *value = get_bits_long(j->gb, width);
    } else {
        put_bits(j->pb, width, (uint32_t)written);
        *value = written;
    }
    return true;
}

static int vp9_cbs_code(VP9SyntaxJob *j, unsigned kind, unsigned width, unsigned low, unsigned high,
                        const char *name, const int *subs, uint64_t *value)
{
    const int left = j->gb ? get_bits_left(j->gb) : put_bits_left(j->pb);
    uint64_t status, decoded;
#if CBS_TRACE
    GetBitContext before;
    int start = 0;
    if (j->ctx->trace_enable) {
        if (j->gb) before = *j->gb;
        else start = put_bits_count(j->pb);
    }
#endif
    av_assert0(vive_vp9_cbs_number((uintptr_t)j, !!j->pb, kind, width, low, high, *value,
                                   FFMAX(left, 0), &status, &decoded));
    if (status == 1) {
        if (j->pb) return AVERROR(ENOSPC);
        const char *type = kind == 1 ? "signed" : kind == 2 ? "increment" : "le";
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Invalid %s value at %s: bitstream ended.\n", type, name);
        return AVERROR_INVALIDDATA;
    }
    if (status == 2) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s out of range: %"PRIu32", but must be in [%"PRIu32",%"PRIu32"].\n",
               name, (uint32_t)*value, low, high);
        return AVERROR_INVALIDDATA;
    }
    if (j->gb) *value = decoded;
#if CBS_TRACE
    if (j->ctx->trace_enable) {
        if (j->gb)
            j->ctx->trace_read_callback(j->ctx->trace_context, &before, get_bits_count(j->gb) - get_bits_count(&before), name, subs, (int64_t)*value);
        else
            j->ctx->trace_write_callback(j->ctx->trace_context, j->pb, put_bits_count(j->pb) - start, name, subs, (int64_t)*value);
    }
#endif
    return 0;
}

bool ff_vive_vp9_cbs_member(uint64_t handle, uint64_t id, uint64_t op, uint64_t width, uint64_t low,
                            uint64_t high, uint64_t a, uint64_t b, uint64_t *result)
{
    VP9SyntaxJob *j = (VP9SyntaxJob *)(uintptr_t)handle;
    const VP9Member *m = &vp9_members[id];
    uint8_t *base = m->state ? j->ctx->priv_data : j->raw;
    uint8_t *p = base + m->offset + a * m->outer + b * m->inner;
    const int load = op == 5 || (!j->gb && op != 6);
    uint64_t v = m->width && load ? vp9_member_load(p, m) : low;
    const int indices[3] = { m->rank, (int)a, (int)b };
    const int *subs = m->rank ? indices : NULL;
    const char *name = m->name;
    if (op == 5) {
        *result = v;
        return true;
    }
    if (op == 4 || op == 6) {
        if (op == 6 || j->gb) {
            v = low;
            vp9_member_store(p, m, v);
        } else if (v != low) {
            av_log(j->ctx->log_ctx, AV_LOG_WARNING, "Warning: %s does not match inferred value: %"PRId64", but should be %"PRId64".\n",
                   name, (int64_t)v, (int64_t)low);
        }
        *result = v;
        return true;
    }
    if (op == 7 || op == 9) {
        name = m->coded_name;
        v = op == 7 ? v != 0 : v != 255;
    } else if (op == 8 || op == 10) {
        name = m->value_name;
    }
    if (op == 1 || op == 2 || op == 3 || op == 8) {
        j->error = vp9_cbs_code(j, op == 8 ? 1 : op, width, low, high, name, subs, &v);
    } else {
        const int simple = op == 0 && !subs;
        uint32_t value = (uint32_t)v;
        if (j->gb)
            j->error = simple ? ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, name, &value) :
                                ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, &value, low, high);
        else
            j->error = simple ? ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, name, value) :
                                ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, value, low, high);
        v = value;
    }
    if (j->error < 0) return false;
    if (j->gb && op != 7 && op != 9 && op != 11) vp9_member_store(p, m, v);
    *result = v;
    return true;
}

bool ff_vive_vp9_cbs_event(uint64_t handle, uint64_t action, uint64_t *result)
{
    VP9SyntaxJob *j = (VP9SyntaxJob *)(uintptr_t)handle;
    *result = 0;
    if (action <= 1) {
        ff_cbs_trace_header(j->ctx, action ? "Superframe Index" : "Frame");
    } else if (action == 2) {
        const int pos = j->gb ? get_bits_count(j->gb) : put_bits_count(j->pb);
        *result = -pos & 7;
    } else {
        const CodedBitstreamVP9Context *v = j->ctx->priv_data;
        const VP9RawFrameHeader *f = j->raw;
        av_log(j->ctx->log_ctx, AV_LOG_DEBUG, "Frame:  size %dx%d  subsample %dx%d  bit_depth %d  tiles %dx%d.\n",
               v->frame_width, v->frame_height, v->subsampling_x, v->subsampling_y, v->bit_depth,
               1 << f->tile_cols_log2, 1 << f->tile_rows_log2);
    }
    return true;
}
