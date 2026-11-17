/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cbs_av1_writer_api.h"

#if CBS_WRITE
typedef struct ViveAV1CBSWriter {
    CodedBitstreamContext *ctx;
    CodedBitstreamUnit *unit;
    AV1RawOBU *obu;
    PutBitContext *bits, size_field;
    AV1RawTileData *tile;
    CodedBitstreamAV1Context saved;
} ViveAV1CBSWriter;

static inline ViveAV1CBSWriter *av1_writer(uint64_t job)
{
    return (ViveAV1CBSWriter *)(uintptr_t)job;
}

bool CBS_AV1_WRITE_BEGIN(uint64_t job, uint64_t *status)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    CodedBitstreamAV1Context *priv = w->ctx->priv_data;
    w->obu->header.obu_has_size_field = 1;
    w->saved = *priv;
    if (priv->sequence_header_ref)
        w->saved.sequence_header_ref = av_refstruct_ref(priv->sequence_header_ref);
    if (priv->frame_header_ref) {
        w->saved.frame_header_ref = av_buffer_ref(priv->frame_header_ref);
        if (!w->saved.frame_header_ref) {
            *status = AVERROR(ENOMEM);
            return true;
        }
    }
    *status = cbs_av1_write_obu_header(w->ctx, w->bits, &w->obu->header);
    return true;
}

bool CBS_AV1_RESERVE_SIZE(uint64_t job, uint64_t bytes, uint64_t *start)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    w->size_field = *w->bits;
    for (unsigned i = 0; i < bytes; i++)
        put_bits(w->bits, 8, 0);
    *start = put_bits_count(w->bits);
    return true;
}

/* Each alternative binds a typed OBU union member to its syntax writer. */
bool CBS_AV1_EMIT_SYNTAX(uint64_t job, uint64_t kind, uint64_t *status)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    CodedBitstreamContext *ctx = w->ctx;
    AV1RawOBU *o = w->obu;
    PutBitContext *p = w->bits;
    switch (kind) {
    case AV1_OBU_SEQUENCE_HEADER:
        *status = cbs_av1_write_sequence_header_obu(ctx, p, &o->obu.sequence_header);
        break;
    case AV1_OBU_TEMPORAL_DELIMITER:
        *status = cbs_av1_write_temporal_delimiter_obu(ctx, p);
        break;
    case AV1_OBU_FRAME_HEADER: case AV1_OBU_REDUNDANT_FRAME_HEADER:
        *status = cbs_av1_write_frame_header_obu(ctx, p, &o->obu.frame_header,
                                                 kind == AV1_OBU_REDUNDANT_FRAME_HEADER, NULL);
        break;
    case AV1_OBU_FRAME:
        *status = cbs_av1_write_frame_obu(ctx, p, &o->obu.frame, NULL);
        break;
    case AV1_OBU_TILE_GROUP: {
        AV1RawTileGroup *group = o->header.obu_type == AV1_OBU_FRAME
                               ? &o->obu.frame.tile_group : &o->obu.tile_group;
        *status = cbs_av1_write_tile_group_obu(ctx, p, group);
        w->tile = &group->tile_data;
        break;
    }
#if CBS_AV1_OBU_TILE_LIST
    case AV1_OBU_TILE_LIST:
        *status = cbs_av1_write_tile_list_obu(ctx, p, &o->obu.tile_list);
        w->tile = &o->obu.tile_list.tile_data;
        break;
#endif
#if CBS_AV1_OBU_METADATA
    case AV1_OBU_METADATA:
        *status = cbs_av1_write_metadata_obu(ctx, p, &o->obu.metadata);
        break;
#endif
#if CBS_AV1_OBU_PADDING
    case AV1_OBU_PADDING:
        *status = cbs_av1_write_padding_obu(ctx, p, &o->obu.padding);
        break;
#endif
    default:
        *status = AVERROR(ENOSYS);
    }
    return true;
}

bool CBS_AV1_WRITE_KEEP_SEQUENCE(uint64_t job, uint64_t *status)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    CodedBitstreamAV1Context *priv = w->ctx->priv_data;
    av_refstruct_unref(&priv->sequence_header_ref);
    priv->sequence_header = NULL;
    int rc = CBS_FUNC(make_unit_refcounted)(w->ctx, w->unit);
    if (rc >= 0) {
        priv->sequence_header_ref = av_refstruct_ref(w->unit->content_ref);
        priv->sequence_header = &w->obu->obu.sequence_header;
    }
    *status = rc;
    return true;
}

bool CBS_AV1_WRITTEN_BITS(uint64_t job, uint64_t *bits)
{
    *bits = put_bits_count(av1_writer(job)->bits);
    return true;
}
bool CBS_AV1_WRITE_TRAILING(uint64_t job, uint64_t bits, uint64_t *status)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    *status = cbs_av1_write_trailing_bits(w->ctx, w->bits, bits);
    return true;
}
bool CBS_AV1_TILE_BYTES(uint64_t job, uint64_t *bytes)
{
    *bytes = av1_writer(job)->tile->data_size;
    return true;
}
bool CBS_AV1_WRITE_SIZE(uint64_t job, uint64_t length, uint64_t *status)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    const CodedBitstreamAV1Context *priv = w->ctx->priv_data;
    w->obu->obu_size = length;
    av_assert0(!(put_bits_count(w->bits) & 7));
    flush_put_bits(w->bits);
    *w->bits = w->size_field;
    *status = cbs_av1_write_leb128(w->ctx, w->bits, "obu_size", length, priv->fixed_obu_size_length);
    return true;
}
bool CBS_AV1_PAYLOAD_SPACE(uint64_t job, uint64_t *data, uint64_t *available)
{
    PutBitContext *p = av1_writer(job)->bits;
    *data = put_bits_count(p) / 8;
    flush_put_bits(p);
    *available = put_bytes_left(p, 0);
    return true;
}
bool CBS_AV1_INSTALL_PAYLOAD(uint64_t job, uint64_t original, uint64_t dest,
                             uint64_t header, uint64_t tile)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    PutBitContext *p = w->bits;
    if (!VIVE_CBS_ROOT(av1_place_payload)(p->buf, p->buf_end - p->buf,
                                         w->tile ? w->tile->data : NULL, tile,
                                         original, dest, header, 0))
        return false;
    skip_put_bytes(p, header + tile);
    return true;
}
bool CBS_AV1_WRITE_ROLLBACK(uint64_t job)
{
    ViveAV1CBSWriter *w = av1_writer(job);
    CodedBitstreamAV1Context *priv = w->ctx->priv_data;
    av_refstruct_unref(&priv->sequence_header_ref);
    av_buffer_unref(&priv->frame_header_ref);
    *priv = w->saved;
    w->saved.sequence_header_ref = NULL;
    w->saved.frame_header_ref = NULL;
    return true;
}

static inline CodedBitstreamFragment *av1_output_fragment(uint64_t job)
{
    return (CodedBitstreamFragment *)(uintptr_t)job;
}
bool CBS_AV1_UNIT_BYTES(uint64_t job, uint64_t index, uint64_t *size)
{
    *size = av1_output_fragment(job)->units[index].data_size;
    return true;
}
bool CBS_AV1_ALLOC_FRAGMENT(uint64_t job, uint64_t size, uint64_t *status)
{
    CodedBitstreamFragment *f = av1_output_fragment(job);
    f->data_ref = av_buffer_alloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (f->data_ref) {
        f->data = f->data_ref->data;
        if (!VIVE_CBS_ROOT(av1_place_payload)(f->data, f->data_ref->size, NULL, 0,
                                             size, size, 0, AV_INPUT_BUFFER_PADDING_SIZE))
            return false;
    }
    *status = f->data_ref ? 0 : AVERROR(ENOMEM);
    return true;
}
bool CBS_AV1_COPY_UNIT(uint64_t job, uint64_t index, uint64_t offset, uint64_t *size)
{
    CodedBitstreamFragment *f = av1_output_fragment(job);
    const CodedBitstreamUnit *u = &f->units[index];
    *size = u->data_size;
    return VIVE_CBS_ROOT(av1_place_payload)(f->data, f->data_ref->size, u->data, u->data_size,
                                           offset, offset, 0, 0);
}
bool CBS_AV1_PUBLISH_FRAGMENT(uint64_t job, uint64_t size)
{
    av1_output_fragment(job)->data_size = size;
    return true;
}
#endif

static int cbs_av1_write_obu(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *bits)
{
#if CBS_WRITE
    const CodedBitstreamAV1Context *priv = ctx->priv_data;
    ViveAV1CBSWriter w = {.ctx = ctx, .unit = unit, .obu = unit->content, .bits = bits};
    uint64_t status;
    bool ok = VIVE_CBS_ROOT(av1_write_unit)((uintptr_t)&w, w.obu->header.obu_type,
                                            priv->fixed_obu_size_length, AVERROR(ENOSPC), &status);
    av_refstruct_unref(&w.saved.sequence_header_ref);
    av_buffer_unref(&w.saved.frame_header_ref);
    return ok ? (int)status : AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}

static int cbs_av1_assemble_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *fragment)
{
#if CBS_WRITE
    uint64_t status;
    return VIVE_CBS_ROOT(av1_assemble)((uintptr_t)fragment, fragment->nb_units, &status)
         ? (int)status : AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}
