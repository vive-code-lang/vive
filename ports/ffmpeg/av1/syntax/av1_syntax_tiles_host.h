/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_TILES_HOST_H
#define VIVE_AV1_SYNTAX_TILES_HOST_H
#include "av1_syntax_tiles_api.h"

static inline CodedBitstreamAV1Context *av1_tiles_context(uint64_t address)
{
    return ((AV1SyntaxJob *)(uintptr_t)address)->ctx->priv_data;
}

bool AV1_TILE_CLOCK(uint64_t job, uint64_t *enabled, uint64_t *bits, uint64_t *order)
{
    const CodedBitstreamAV1Context *p = av1_tiles_context(job);
    *enabled = p->sequence_header->enable_order_hint;
    *bits = p->sequence_header->order_hint_bits_minus_1;
    *order = p->order_hint;
    return true;
}
bool AV1_TILE_REF_ORDER(uint64_t job, uint64_t slot, uint64_t *order)
{
    *order = av1_tiles_context(job)->ref[slot].order_hint;
    return true;
}
bool AV1_TILE_SIZE_LIMITS(uint64_t job, uint64_t *width_bits, uint64_t *height_bits,
                          uint64_t *width, uint64_t *height)
{
    const AV1RawSequenceHeader *seq = av1_tiles_context(job)->sequence_header;
    *width_bits = seq->frame_width_bits_minus_1;
    *height_bits = seq->frame_height_bits_minus_1;
    *width = seq->max_frame_width_minus_1;
    *height = seq->max_frame_height_minus_1;
    return true;
}
bool AV1_TILE_SHAPE(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *large, uint64_t *superres)
{
    const CodedBitstreamAV1Context *p = av1_tiles_context(job);
    *width = p->frame_width;
    *height = p->frame_height;
    *large = p->sequence_header->use_128x128_superblock;
    *superres = p->sequence_header->enable_superres;
    return true;
}
bool AV1_TILE_PICTURE(uint64_t job, uint64_t width, uint64_t height)
{
    CodedBitstreamAV1Context *p = av1_tiles_context(job);
    p->frame_width = width;
    p->frame_height = height;
    return true;
}
bool AV1_TILE_SUPERRES(uint64_t job, uint64_t full, uint64_t width)
{
    CodedBitstreamAV1Context *p = av1_tiles_context(job);
    p->upscaled_width = full;
    p->frame_width = width;
    return true;
}
bool AV1_TILE_RENDER(uint64_t job, uint64_t width, uint64_t height)
{
    CodedBitstreamAV1Context *p = av1_tiles_context(job);
    p->render_width = width;
    p->render_height = height;
    return true;
}
bool AV1_TILE_REF_SHAPE(uint64_t address, uint64_t role, uint64_t index,
                        uint64_t *width, uint64_t *height, uint64_t *render_w, uint64_t *render_h)
{
    const AV1ReferenceFrameState *ref = &av1_tiles_context(address)->ref[index];
    if (!ref->valid) {
        AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
        av_log(job->ctx->log_ctx, AV_LOG_ERROR, "Missing reference frame needed for frame size "
               "(ref = %d, ref_frame_idx = %d).\n", (int)role, (int)index);
        job->error = AVERROR_INVALIDDATA;
        return false;
    }
    *width = ref->upscaled_width;
    *height = ref->frame_height;
    *render_w = ref->render_width;
    *render_h = ref->render_height;
    return true;
}
bool AV1_TILE_SET_GRID(uint64_t job, uint64_t cols, uint64_t rows)
{
    CodedBitstreamAV1Context *p = av1_tiles_context(job);
    p->tile_cols = cols;
    p->tile_rows = rows;
    return true;
}
bool AV1_TILE_GRID(uint64_t job, uint64_t *cols, uint64_t *rows, uint64_t *next)
{
    const CodedBitstreamAV1Context *p = av1_tiles_context(job);
    *cols = p->tile_cols;
    *rows = p->tile_rows;
    *next = p->tile_num;
    return true;
}
bool AV1_TILE_NEXT(uint64_t job, uint64_t next)
{
    av1_tiles_context(job)->tile_num = next;
    return true;
}
#endif
