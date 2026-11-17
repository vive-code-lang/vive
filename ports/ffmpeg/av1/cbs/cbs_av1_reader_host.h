/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cbs_av1_reader_api.h"

#if CBS_READ
typedef struct {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *fragment;
    CodedBitstreamUnit *unit;
    GetBitContext bits;
    AV1RawOBUHeader temporary;
} ViveAV1CBSReader;

static inline AV1RawTileGroup *av1_input_group(ViveAV1CBSReader *r)
{
    AV1RawOBU *o = r->unit->content;
    return r->unit->type == AV1_OBU_FRAME ? &o->obu.frame.tile_group : &o->obu.tile_group;
}

bool CBS_AV1_OBU_HEADER(uint64_t job, uint64_t *status, uint64_t *kind, uint64_t *sized, uint64_t *extension)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    AV1RawOBUHeader *h = r->unit ? &((AV1RawOBU *)r->unit->content)->header : &r->temporary;
    int ret = cbs_av1_read_obu_header(r->ctx, &r->bits, h);
    *status = ret;
    *kind = ret < 0 ? 0 : h->obu_type;
    *sized = ret < 0 ? 0 : h->obu_has_size_field;
    *extension = ret < 0 ? 0 : h->obu_extension_flag;
    return true;
}

bool CBS_AV1_OBU_LENGTH(uint64_t job, uint64_t *status, uint64_t *length)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *length = 0;
    *status = cbs_av1_read_leb128(r->ctx, &r->bits, "obu_size", length);
    return true;
}

bool CBS_AV1_BIT_POSITION(uint64_t job, uint64_t *bits)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *bits = get_bits_count(&r->bits);
    return true;
}

bool CBS_AV1_READ_LOG(uint64_t job, uint64_t reason, uint64_t a, uint64_t b)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    switch (reason) {
    case 0: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Invalid fragment: too large (%zu bytes).\n", (size_t)a); break;
    case 1: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Unknown version %d of AV1CodecConfigurationRecord found!\n", (int)a); break;
    case 2: av_log(r->ctx->log_ctx, AV_LOG_WARNING, "Undersized AV1CodecConfigurationRecord v%d found!\n", (int)a); break;
    case 3: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Invalid OBU: fragment too short (%zu bytes).\n", (size_t)a); break;
    case 4: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Invalid OBU length: %"PRIu64", but only %zu bytes remaining in fragment.\n", a, (size_t)b); break;
    case 5: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Invalid OBU length: unit too short (%zu).\n", (size_t)a); break;
    case 6: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Bitstream ended before any data in tile group (%d bits read).\n", (int)a); break;
    case 7: av_log(r->ctx->log_ctx, AV_LOG_ERROR, "Invalid Operating Point %d requested. Must not be higher than %u.\n", (int)a, (unsigned)b); break;
    }
    return true;
}

bool CBS_AV1_SPLIT_AT(uint64_t job, uint64_t offset, uint64_t length)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    init_get_bits(&r->bits, r->fragment->data+offset, 8*length);
    return true;
}

bool CBS_AV1_APPEND(uint64_t job, uint64_t offset, uint64_t length, uint64_t kind, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *status = CBS_FUNC(append_unit_data)(r->fragment, kind, r->fragment->data+offset, length, r->fragment->data_ref);
    return true;
}

bool CBS_AV1_ALLOC_UNIT(uint64_t job, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *status = CBS_FUNC(alloc_unit_content)(r->ctx, r->unit);
    return true;
}

bool CBS_AV1_START_UNIT(uint64_t job, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *status = init_get_bits(&r->bits, r->unit->data, 8*r->unit->data_size);
    return true;
}

bool CBS_AV1_SET_SIZE(uint64_t job, uint64_t size)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    ((AV1RawOBU *)r->unit->content)->obu_size = size;
    return true;
}

bool CBS_AV1_LAYER(uint64_t job, uint64_t *point, uint64_t *temporal, uint64_t *spatial)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    const CodedBitstreamAV1Context *p = r->ctx->priv_data;
    *point = p->operating_point_idc;
    *temporal = p->temporal_id;
    *spatial = p->spatial_id;
    return true;
}

bool CBS_AV1_PARSE_SYNTAX(uint64_t job, uint64_t type, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    CodedBitstreamContext *ctx = r->ctx;
    GetBitContext *bits = &r->bits;
    AV1RawOBU *o = r->unit->content;
    switch (type) {
    case AV1_OBU_SEQUENCE_HEADER: *status = cbs_av1_read_sequence_header_obu(ctx,bits,&o->obu.sequence_header); break;
    case AV1_OBU_TEMPORAL_DELIMITER: *status = cbs_av1_read_temporal_delimiter_obu(ctx,bits); break;
    case AV1_OBU_FRAME_HEADER:
    case AV1_OBU_REDUNDANT_FRAME_HEADER:
        *status = cbs_av1_read_frame_header_obu(ctx,bits,&o->obu.frame_header,type == AV1_OBU_REDUNDANT_FRAME_HEADER,r->unit->data_ref);
        break;
    case AV1_OBU_FRAME: *status = cbs_av1_read_frame_obu(ctx,bits,&o->obu.frame,r->unit->data_ref); break;
    case AV1_OBU_TILE_GROUP: *status = cbs_av1_read_tile_group_obu(ctx,bits,av1_input_group(r)); break;
#if CBS_AV1_OBU_TILE_LIST
    case AV1_OBU_TILE_LIST: *status = cbs_av1_read_tile_list_obu(ctx,bits,&o->obu.tile_list); break;
#endif
#if CBS_AV1_OBU_METADATA
    case AV1_OBU_METADATA: *status = cbs_av1_read_metadata_obu(ctx,bits,&o->obu.metadata); break;
#endif
#if CBS_AV1_OBU_PADDING
    case AV1_OBU_PADDING: *status = cbs_av1_read_padding_obu(ctx,bits,&o->obu.padding); break;
#endif
    default: *status = AVERROR(ENOSYS); break;
    }
    return true;
}

bool CBS_AV1_POINT_SETTING(uint64_t job, uint64_t *selected, uint64_t *max)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    const CodedBitstreamAV1Context *p = r->ctx->priv_data;
    const AV1RawOBU *o = r->unit->content;
    *selected = p->operating_point;
    *max = o->obu.sequence_header.operating_points_cnt_minus_1;
    return true;
}

bool CBS_AV1_SELECT_POINT(uint64_t job, uint64_t index)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    CodedBitstreamAV1Context *p = r->ctx->priv_data;
    AV1RawOBU *o = r->unit->content;
    p->operating_point_idc = o->obu.sequence_header.operating_point_idc[index];
    return true;
}

bool CBS_AV1_KEEP_SEQUENCE(uint64_t job)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    CodedBitstreamAV1Context *p = r->ctx->priv_data;
    AV1RawOBU *o = r->unit->content;
    av_refstruct_replace(&p->sequence_header_ref, r->unit->content_ref);
    p->sequence_header = &o->obu.sequence_header;
    return true;
}

bool CBS_AV1_TILE_REFERENCE(uint64_t job, uint64_t target, uint64_t offset, uint64_t length, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    uint8_t **data;
    size_t *size;
    AVBufferRef **ref;
#if CBS_AV1_OBU_TILE_LIST
    if (target == 2) {
        AV1RawTileData *t = &((AV1RawOBU *)r->unit->content)->obu.tile_list.tile_data;
        data = &t->data;
        size = &t->data_size;
        ref = &t->data_ref;
    } else
#endif
    {
        AV1RawTileGroup *g = av1_input_group(r);
        data = target ? &g->tile_data.data : &g->data;
        size = target ? &g->tile_data.data_size : &g->data_size;
        ref = target ? &g->tile_data.data_ref : &g->data_ref;
    }
    *ref = av_buffer_ref(r->unit->data_ref);
    if (!*ref) { *status = AVERROR(ENOMEM); return true; }
    *data = r->unit->data + offset;
    *size = length;
    *status = 0;
    return true;
}

bool CBS_AV1_READ_TRAILING(uint64_t job, uint64_t count, uint64_t *status)
{
    ViveAV1CBSReader *r = (ViveAV1CBSReader *)(uintptr_t)job;
    *status = cbs_av1_read_trailing_bits(r->ctx, &r->bits, count);
    return true;
}

#endif

static int cbs_av1_split_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag, int header)
{
#if CBS_READ
    ViveAV1CBSReader r = {.ctx = ctx, .fragment = frag};
    uint64_t status;
    int trace = ctx->trace_enable;
    ctx->trace_enable = 0;
    bool ok = VIVE_CBS_ROOT(av1_split)((uintptr_t)&r, frag->data, frag->data_size, header, AVERROR_INVALIDDATA, &status);
    ctx->trace_enable = trace;
    return ok ? (int)status : AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}

static int cbs_av1_read_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
#if CBS_READ
    ViveAV1CBSReader r = {.ctx = ctx, .unit = unit};
    uint64_t status;
    return VIVE_CBS_ROOT(av1_read_unit)((uintptr_t)&r, unit->data_size, AVERROR_INVALIDDATA, AVERROR(EINVAL),
                                        AVERROR(EAGAIN), &status) ? (int)status : AVERROR_BUG;
#else
    return AVERROR(ENOSYS);
#endif
}
