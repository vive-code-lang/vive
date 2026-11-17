/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_FRAME_HOST_H
#define VIVE_AV1_SYNTAX_FRAME_HOST_H
#include "av1_syntax_frame_api.h"

enum { AV1_S_RAW, AV1_S_CONTEXT, AV1_S_SEQUENCE, AV1_S_REFERENCE };

static void *av1_frame_record(AV1SyntaxJob *job, unsigned owner, unsigned slot)
{
    CodedBitstreamAV1Context *priv = job->ctx->priv_data;
    switch (owner) {
    case AV1_S_RAW:      return job->record;
    case AV1_S_CONTEXT:  return priv;
    case AV1_S_SEQUENCE: return priv->sequence_header;
    default:             return &priv->ref[slot];
    }
}

bool AV1_FRAME_READ(uint64_t address, uint64_t owner, uint64_t slot,
                    uint64_t field, uint64_t index, uint64_t *value)
{
    AV1SyntaxJob projected = *(AV1SyntaxJob *)(uintptr_t)address;
    projected.record = av1_frame_record(&projected, owner, slot);
    return AV1_SYNTAX_GET((uintptr_t)&projected, field, index, 0, value);
}

bool AV1_FRAME_WRITE(uint64_t address, uint64_t owner, uint64_t slot,
                     uint64_t field, uint64_t index, uint64_t value)
{
    AV1SyntaxJob projected = *(AV1SyntaxJob *)(uintptr_t)address;
    projected.record = av1_frame_record(&projected, owner, slot);
    return AV1_SYNTAX_SET((uintptr_t)&projected, field, value, index, 0);
}

/* The three native structs store the same prediction tables at different offsets. */
bool AV1_FRAME_TRANSFER(uint64_t address, uint64_t target, uint64_t ti,
                        uint64_t source, uint64_t si, uint64_t group)
{
    static const struct { size_t offset[4], size; } tables[] = {
#define TABLE(member) { { offsetof(AV1RawFrameHeader, member), offsetof(CodedBitstreamAV1Context, member), \
                          0, offsetof(AV1ReferenceFrameState, member) }, sizeof(((AV1ReferenceFrameState *)0)->member) }
        TABLE(loop_filter_ref_deltas), TABLE(loop_filter_mode_deltas),
        TABLE(feature_enabled), TABLE(feature_value),
#undef TABLE
    };
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    uint8_t *dest = av1_frame_record(job, target, ti);
    const uint8_t *src = av1_frame_record(job, source, si);
    memcpy(dest + tables[group].offset[target], src + tables[group].offset[source], tables[group].size);
    return true;
}

bool AV1_FRAME_ZERO(uint64_t address, uint64_t slot)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    CodedBitstreamAV1Context *priv = job->ctx->priv_data;
    memset(&priv->ref[slot], 0, sizeof(priv->ref[slot]));
    return true;
}

typedef struct AV1FrameMethods {
    int (*run)(AV1SyntaxJob *, unsigned);
} AV1FrameMethods;

bool AV1_FRAME_CHILD(uint64_t address, uint64_t child)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    const AV1FrameMethods *methods = job->aux;
    return av1_syntax_status(job, methods->run(job, child));
}

bool AV1_FRAME_EVENT(uint64_t address, uint64_t event, uint64_t value)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    CodedBitstreamContext *ctx = job->ctx;
    CodedBitstreamAV1Context *priv = ctx->priv_data;
    switch (event) {
    case 0:
        if (priv->sequence_header) return true;
        av_log(ctx->log_ctx, AV_LOG_ERROR, "No sequence header available: "
               "unable to decode frame header.\n");
        break;
    case 1:
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Missing reference frame needed for "
               "show_existing_frame (frame_to_show_map_idx = %d).\n", (int)value);
        break;
    case 2:
        av_log(ctx->log_ctx, AV_LOG_DEBUG, "Frame %d:  size %dx%d  "
               "upscaled %d  render %dx%d  subsample %dx%d  "
               "bitdepth %d  tiles %dx%d.\n", priv->order_hint,
               priv->frame_width, priv->frame_height, priv->upscaled_width,
               priv->render_width, priv->render_height,
               priv->sequence_header->color_config.subsampling_x + 1,
               priv->sequence_header->color_config.subsampling_y + 1,
               priv->bit_depth, priv->tile_rows, priv->tile_cols);
        return true;
    case 3:
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid repeated frame header OBU.\n");
        break;
    case 4: CBS_FUNC(trace_header)(ctx, "Redundant Frame Header"); return true;
    case 5:
        av_log(ctx->log_ctx, AV_LOG_ERROR, "Invalid redundant frame header OBU.\n");
        break;
    case 6: CBS_FUNC(trace_header)(ctx, "Redundant Frame Header (used as Frame Header)"); return true;
    case 7: CBS_FUNC(trace_header)(ctx, "Frame Header"); return true;
    }
    return av1_syntax_status(job, AVERROR_INVALIDDATA);
}

bool AV1_FRAME_CURSOR(uint64_t address, uint64_t *position, uint64_t *reading, uint64_t *backing)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    *reading = job->gb != NULL;
    *backing = job->buffer != NULL;
    *position = job->gb ? get_bits_count(job->gb) : put_bits_count(job->pb);
    return true;
}

bool AV1_FRAME_CACHE(uint64_t address, uint64_t start, uint64_t bits, uint64_t bytes, uint64_t borrow)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    CodedBitstreamAV1Context *priv = job->ctx->priv_data;
    uint8_t *first;
    av_buffer_unref(&priv->frame_header_ref);
    if (job->gb) {
        first = (uint8_t *)job->gb->buffer + start / 8;
    } else {
        PutBitContext copy = *job->pb;
        flush_put_bits(&copy);
        first = job->pb->buf + start / 8;
    }
    priv->frame_header_size = bits;
    priv->frame_header_ref = borrow ? av_buffer_ref(job->buffer)
                                    : av_buffer_alloc(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!priv->frame_header_ref)
        return av1_syntax_status(job, AVERROR(ENOMEM));
    if (borrow) {
        priv->frame_header = first;
    } else {
        priv->frame_header = priv->frame_header_ref->data;
        memcpy(priv->frame_header, first, bytes);
    }
    return true;
}

bool AV1_FRAME_EXACT(uint64_t address, uint64_t index, uint64_t bits, uint64_t value)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    const int subs[] = { 1, (int)index };
    const char *name = "frame_header_copy[i]";
    if (job->gb) {
        uint32_t read;
        return av1_syntax_status(job, CBS_FUNC(read_unsigned)(job->ctx, job->gb, bits, name, subs,
                                                               &read, value, value));
    }
#if CBS_WRITE
    return av1_syntax_status(job, CBS_FUNC(write_unsigned)(job->ctx, job->pb, bits, name, subs,
                                                            value, value, value));
#else
    return false;
#endif
}
#endif
