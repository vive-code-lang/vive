/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avc_cbs.h>

typedef struct FFViveAVCUnit {
    CodedBitstreamContext *ctx;
    CodedBitstreamH264Context *h264;
    CodedBitstreamUnit *unit;
    GetBitContext gb;
    PutBitContext *pb;
    unsigned id;
    int sequence;
    int error;
} FFViveAVCUnit;

static FFViveAVCUnit *avcu(uint64_t h) { return (FFViveAVCUnit *)(uintptr_t)h; }

bool ff_vive_avcu_open(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    j->error = init_get_bits(&j->gb, j->unit->data, 8 * j->unit->data_size);
    return j->error >= 0;
}

bool ff_vive_avcu_allocate(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    j->error = ff_cbs_alloc_unit_content(j->ctx, j->unit);
    return j->error >= 0;
}

#define AVCU_SYNTAX(name, body) \
static int avcu_##name(FFViveAVCUnit *j) \
{ \
    return j->pb ? cbs_h264_write_##name(j->ctx, j->pb, body) \
                 : cbs_h264_read_##name(j->ctx, &j->gb, body); \
}
AVCU_SYNTAX(slice_header, &((H264RawSlice *)j->unit->content)->header)
AVCU_SYNTAX(sps, j->unit->content)
AVCU_SYNTAX(pps, j->unit->content)
AVCU_SYNTAX(sps_extension, j->unit->content)
AVCU_SYNTAX(sei, j->unit->content)
AVCU_SYNTAX(aud, j->unit->content)
AVCU_SYNTAX(end_of_sequence, j->unit->content)
AVCU_SYNTAX(end_of_stream, j->unit->content)
AVCU_SYNTAX(filler, j->unit->content)
#undef AVCU_SYNTAX

bool ff_vive_avcu_syntax(uint64_t h, uint64_t entry)
{
    static int (*const syntax[])(FFViveAVCUnit *) = {
        [H264_NAL_SLICE]        = avcu_slice_header,
        [H264_NAL_SEI]          = avcu_sei,
        [H264_NAL_SPS]          = avcu_sps,
        [H264_NAL_PPS]          = avcu_pps,
        [H264_NAL_AUD]          = avcu_aud,
        [H264_NAL_END_SEQUENCE] = avcu_end_of_sequence,
        [H264_NAL_END_STREAM]   = avcu_end_of_stream,
        [H264_NAL_FILLER_DATA]  = avcu_filler,
        [H264_NAL_SPS_EXT]      = avcu_sps_extension,
    };
    FFViveAVCUnit *j = avcu(h);
    j->error = syntax[entry](j);
    return j->error >= 0;
}

bool ff_vive_avcu_missing_writer(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Write unimplemented for NAL unit type %"PRIu32".\n",
           j->unit->type);
    return true;
}

bool ff_vive_avcu_select_parameter(uint64_t h, uint64_t entry)
{
    FFViveAVCUnit *j = avcu(h);
    j->sequence = entry == H264_NAL_SPS;
    j->id = j->sequence ? ((H264RawSPS *)j->unit->content)->seq_parameter_set_id
                        : ((H264RawPPS *)j->unit->content)->pic_parameter_set_id;
    return true;
}

bool ff_vive_avcu_refcount(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    j->error = ff_cbs_make_unit_refcounted(j->ctx, j->unit);
    return j->error >= 0;
}

bool ff_vive_avcu_matches(uint64_t h, uint64_t *match)
{
    FFViveAVCUnit *j = avcu(h);
    *match = j->sequence ? j->h264->sps[j->id] == j->h264->active_sps
                         : j->h264->pps[j->id] == j->h264->active_pps;
    return true;
}

bool ff_vive_avcu_clear_active(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    if (j->sequence)
        j->h264->active_sps = NULL;
    else
        j->h264->active_pps = NULL;
    return true;
}

bool ff_vive_avcu_store_parameter(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    av_assert0(j->unit->content_ref);
    if (j->sequence)
        av_refstruct_replace(&j->h264->sps[j->id], j->unit->content_ref);
    else
        av_refstruct_replace(&j->h264->pps[j->id], j->unit->content_ref);
    return true;
}

bool ff_vive_avcu_slice_cursor(uint64_t h, uint64_t *more, uint64_t *bit)
{
    GetBitContext *gb = &avcu(h)->gb;
    *more = ff_cbs_h2645_read_more_rbsp_data(gb) != 0;
    *bit = get_bits_count(gb);
    return true;
}

bool ff_vive_avcu_slice_size(uint64_t h, uint64_t size)
{
    ((H264RawSlice *)avcu(h)->unit->content)->data_size = size;
    return true;
}

bool ff_vive_avcu_retain_slice(uint64_t h)
{
    CodedBitstreamUnit *unit = avcu(h)->unit;
    H264RawSlice *slice = unit->content;
    slice->data_ref = av_buffer_ref(unit->data_ref);
    return slice->data_ref != NULL;
}

bool ff_vive_avcu_publish_slice(uint64_t h, uint64_t offset, uint64_t start)
{
    CodedBitstreamUnit *unit = avcu(h)->unit;
    H264RawSlice *slice = unit->content;
    slice->data = unit->data + offset;
    slice->data_bit_start = start;
    return true;
}

bool ff_vive_avcu_has_slice(uint64_t h, uint64_t *present)
{
    *present = ((H264RawSlice *)avcu(h)->unit->content)->data != NULL;
    return true;
}

bool ff_vive_avcu_write_slice(uint64_t h)
{
    FFViveAVCUnit *j = avcu(h);
    H264RawSlice *slice = j->unit->content;
    j->error = ff_cbs_h2645_write_slice_data(j->ctx, j->pb, slice->data,
                                              slice->data_size, slice->data_bit_start);
    return j->error >= 0;
}

static int avcu_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *pb)
{
    FFViveAVCUnit j = { .ctx = ctx, .h264 = ctx->priv_data, .unit = unit, .pb = pb };
    uint64_t entry, status;
    vive_avc_cbs_syntax(unit->type, &entry);
    if (!vive_avc_cbs_unit((uintptr_t)&j, entry, !pb, unit->data_size,
                           pb ? AVERROR_PATCHWELCOME : AVERROR(ENOSYS), AVERROR_INVALIDDATA,
                           AVERROR(ENOMEM), &status))
        return j.error;
    return (int)(int64_t)status;
}

static int cbs_h264_read_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    return avcu_unit(ctx, unit, NULL);
}

static int cbs_h264_write_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *pb)
{
    return avcu_unit(ctx, unit, pb);
}

typedef struct FFViveAVCDiscard {
    CodedBitstreamContext *ctx;
    const CodedBitstreamUnit *unit;
} FFViveAVCDiscard;

bool ff_vive_avcu_header(uint64_t h, uint64_t *reference, uint64_t *type)
{
    const H264RawSliceHeader *slice = ((FFViveAVCDiscard *)(uintptr_t)h)->unit->content;
    *reference = slice->nal_unit_header.nal_ref_idc;
    *type = slice->slice_type;
    return true;
}

bool ff_vive_avcu_missing_header(uint64_t h)
{
    FFViveAVCDiscard *j = (FFViveAVCDiscard *)(uintptr_t)h;
    av_log(j->ctx->log_ctx, AV_LOG_WARNING, "h264 nal unit header is null, missing decompose?\n");
    return true;
}

static int cbs_h264_discarded_nal_unit(CodedBitstreamContext *ctx, const CodedBitstreamUnit *unit,
                                      enum AVDiscard skip)
{
    FFViveAVCDiscard j = { ctx, unit };
    uint64_t result;
    vive_avc_cbs_discard((uintptr_t)&j, unit->type, (int64_t)skip, !!unit->content, &result);
    return (int)result;
}

bool ff_vive_avcu_release_packet(uint64_t h)
{
    CodedBitstreamH264Context *s = (CodedBitstreamH264Context *)(uintptr_t)h;
    ff_h2645_packet_uninit(&s->common.read_packet);
    return true;
}

bool ff_vive_avcu_release_parameter(uint64_t h, uint64_t list, uint64_t i)
{
    CodedBitstreamH264Context *s = (CodedBitstreamH264Context *)(uintptr_t)h;
    if (list)
        av_refstruct_unref(&s->pps[i]);
    else
        av_refstruct_unref(&s->sps[i]);
    return true;
}

bool ff_vive_avcu_reset_active(uint64_t h)
{
    CodedBitstreamH264Context *s = (CodedBitstreamH264Context *)(uintptr_t)h;
    s->active_sps = NULL;
    s->active_pps = NULL;
    s->last_slice_nal_unit_type = 0;
    return true;
}

static void avcu_finish(CodedBitstreamContext *ctx, int closing)
{
    CodedBitstreamH264Context *s = ctx->priv_data;
    vive_avc_cbs_finish((uintptr_t)s, closing, FF_ARRAY_ELEMS(s->sps), FF_ARRAY_ELEMS(s->pps));
}

static av_cold void cbs_h264_flush(CodedBitstreamContext *ctx) { avcu_finish(ctx, 0); }
static av_cold void cbs_h264_close(CodedBitstreamContext *ctx) { avcu_finish(ctx, 1); }
