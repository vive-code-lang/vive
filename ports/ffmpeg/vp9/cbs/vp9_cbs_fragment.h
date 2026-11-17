/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_cbs_syntax.h"

typedef struct VP9FragmentJob {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    VP9RawSuperframeIndex index;
    AVBufferRef *storage;
    size_t size;
    int assembling, error;
} VP9FragmentJob;

static int vp9_frame_syntax(CodedBitstreamContext *ctx, VP9RawFrame *frame, GetBitContext *gb, PutBitContext *pb)
{
    VP9SyntaxJob job = { ctx, &frame->header, gb, pb };
    return vive_vp9_cbs_frame((uintptr_t)&job) ? 0 : job.error;
}

static int vp9_index_syntax(VP9FragmentJob *f, GetBitContext *gb, PutBitContext *pb)
{
    VP9SyntaxJob job = { f->ctx, &f->index, gb, pb };
    return vive_vp9_cbs_index((uintptr_t)&job) ? 0 : job.error;
}

bool ff_vive_vp9_cbs_read_index(uint64_t handle, uint64_t at, uint64_t size, uint64_t *frames)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    GetBitContext gb;
    j->error = init_get_bits(&gb, j->frag->data + at, 8 * size);
    if (j->error >= 0) j->error = vp9_index_syntax(j, &gb, NULL);
    *frames = j->index.frames_in_superframe_minus_1 + 1;
    return j->error >= 0;
}

bool ff_vive_vp9_cbs_frame_size(uint64_t handle, uint64_t i, uint64_t *size)
{
    const VP9FragmentJob *j = (const VP9FragmentJob *)(uintptr_t)handle;
    *size = j->assembling ? j->frag->units[i].data_size : j->index.frame_sizes[i];
    return true;
}

bool ff_vive_vp9_cbs_append(uint64_t handle, uint64_t pos, uint64_t size)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    j->error = ff_cbs_append_unit_data(j->frag, 0, j->frag->data + pos, size, j->frag->data_ref);
    return j->error >= 0;
}

bool ff_vive_vp9_cbs_notice(uint64_t handle, uint64_t kind, uint64_t i, uint64_t size)
{
    const VP9FragmentJob *j = (const VP9FragmentJob *)(uintptr_t)handle;
    if (kind == 0)
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Frame %d too large in superframe: %"PRIu32" bytes.\n", (int)i, (uint32_t)size);
    else if (kind == 1)
        av_log(j->ctx->log_ctx, AV_LOG_WARNING, "Extra padding at end of superframe: %zu bytes.\n", (size_t)size);
    else
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Too many frames to make superframe: %d.\n", (int)i);
    return true;
}

bool ff_vive_vp9_cbs_share(uint64_t handle)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    CodedBitstreamUnit *unit = &j->frag->units[0];
    j->frag->data_ref = av_buffer_ref(unit->data_ref);
    if (!j->frag->data_ref) { j->error = AVERROR(ENOMEM); return false; }
    j->frag->data = unit->data;
    j->frag->data_size = unit->data_size;
    return true;
}

bool ff_vive_vp9_cbs_reserve(uint64_t handle, uint64_t size)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    j->size = size;
    j->storage = av_buffer_alloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!j->storage) { j->error = AVERROR(ENOMEM); return false; }
    memset(j->storage->data + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;
}

bool ff_vive_vp9_cbs_copy_unit(uint64_t handle, uint64_t i, uint64_t pos)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    const CodedBitstreamUnit *unit = &j->frag->units[i];
    j->index.frame_sizes[i] = unit->data_size;
    return vive_vp9_cbs_payload(unit->data, unit->data_size, j->storage->data + pos, j->size - pos);
}

bool ff_vive_vp9_cbs_finish_index(uint64_t handle, uint64_t offset, uint64_t bytes, uint64_t count, uint64_t magnitude)
{
    VP9FragmentJob *j = (VP9FragmentJob *)(uintptr_t)handle;
    PutBitContext pb;
    j->index.superframe_marker = VP9_SUPERFRAME_MARKER;
    j->index.bytes_per_framesize_minus_1 = magnitude - 1;
    j->index.frames_in_superframe_minus_1 = count - 1;
    init_put_bits(&pb, j->storage->data + offset, bytes);
    j->error = vp9_index_syntax(j, NULL, &pb);
    if (j->error < 0) {
        av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Failed to write superframe index.\n");
        return false;
    }
    flush_put_bits(&pb);
    j->frag->data_ref = j->storage;
    j->frag->data = j->storage->data;
    j->frag->data_size = j->size;
    j->storage = NULL;
    return true;
}

static int cbs_vp9_split_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag, int header)
{
    VP9FragmentJob job = { .ctx = ctx, .frag = frag };
    uint64_t status;
    if (!vive_vp9_cbs_split(frag->data, frag->data_size, (uintptr_t)&job, &status)) return job.error;
    return status ? AVERROR_INVALIDDATA : 0;
}

static int cbs_vp9_read_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    GetBitContext gb;
    int err = init_get_bits(&gb, unit->data, 8 * unit->data_size);
    if (err < 0) return err;
    err = ff_cbs_alloc_unit_content(ctx, unit);
    if (err < 0) return err;
    VP9RawFrame *frame = unit->content;
    err = vp9_frame_syntax(ctx, frame, &gb, NULL);
    if (err < 0) return err;
    const size_t pos = get_bits_count(&gb) / 8;
    if (pos < unit->data_size) {
        frame->data_ref = av_buffer_ref(unit->data_ref);
        if (!frame->data_ref) return AVERROR(ENOMEM);
        frame->data = unit->data + pos;
        frame->data_size = unit->data_size - pos;
    }
    return 0;
}

static int cbs_vp9_write_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *pb)
{
    VP9RawFrame *frame = unit->content;
    int err = vp9_frame_syntax(ctx, frame, NULL, pb);
    if (err < 0) return err;
    if (frame->data) {
        if (frame->data_size > put_bits_left(pb) / 8) return AVERROR(ENOSPC);
        flush_put_bits(pb);
        av_assert0(vive_vp9_cbs_payload(frame->data, frame->data_size, put_bits_ptr(pb), frame->data_size));
        skip_put_bytes(pb, frame->data_size);
    }
    return 0;
}

static int cbs_vp9_assemble_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag)
{
    VP9FragmentJob job = { .ctx = ctx, .frag = frag, .assembling = 1 };
    uint64_t status;
    if (!vive_vp9_cbs_assemble((uintptr_t)&job, frag->nb_units, &status)) {
        av_buffer_unref(&job.storage);
        return job.error;
    }
    return status ? AVERROR(EINVAL) : 0;
}

static av_cold void cbs_vp9_flush(CodedBitstreamContext *ctx)
{
    CodedBitstreamVP9Context *vp9 = ctx->priv_data;
    av_assert0(vive_vp9_cbs_reset_refs((uint8_t *)vp9->ref, sizeof(vp9->ref)));
}
