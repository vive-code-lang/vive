/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_cbs.h>

typedef struct FFViveLCBSUnit {
    CodedBitstreamContext *ctx;
    CodedBitstreamFragment *frag;
    CodedBitstreamUnit *unit;
    GetBitContext gb;
    PutBitContext *pb;
} FFViveLCBSUnit;

static FFViveLCBSUnit *lcbs_unit(uint64_t h)
{
    return (FFViveLCBSUnit *)(uintptr_t)h;
}

static CodedBitstreamH2645Context *lcbs_common(FFViveLCBSUnit *j)
{
    return &((CodedBitstreamLCEVCContext *)j->ctx->priv_data)->common;
}

bool ff_vive_lcbs_mp4(uint64_t h)
{
    lcbs_common(lcbs_unit(h))->mp4 = 1;
    return true;
}

bool ff_vive_lcbs_width(uint64_t h, uint64_t width)
{
    lcbs_common(lcbs_unit(h))->nal_length_size = width;
    return true;
}

bool ff_vive_lcbs_version(uint64_t h, uint64_t version)
{
    av_log(lcbs_unit(h)->ctx->log_ctx, AV_LOG_ERROR, "Invalid LVCC header: first byte %u.\n", (unsigned)version);
    return true;
}

bool ff_vive_lcbs_array(uint64_t h, uint64_t index, uint64_t count, uint64_t type)
{
    av_log(lcbs_unit(h)->ctx->log_ctx, AV_LOG_ERROR,
           "Failed to split LVCC array %d (%d NAL units of type %d).\n", (int)index, (int)count, (int)type);
    return true;
}

bool ff_vive_lcbs_split(uint64_t h, uint64_t start, uint64_t size, uint64_t width,
                        uint64_t prefixed, uint64_t *result)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    int flags = H2645_FLAG_SMALL_PADDING | H2645_FLAG_USE_REF | (prefixed ? H2645_FLAG_IS_NALFF : 0);
    *result = ff_h2645_packet_split(&lcbs_common(j)->read_packet, j->frag->data + start, size,
                                    j->ctx->log_ctx, width, j->ctx->codec->codec_id, flags);
    return true;
}

bool ff_vive_lcbs_append_units(uint64_t h, uint64_t *result)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    *result = ff_cbs_h2645_fragment_add_nals(j->ctx, j->frag, &lcbs_common(j)->read_packet);
    return true;
}

static int cbs_lcevc_split_fragment(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag, int header)
{
    FFViveLCBSUnit j = { .ctx = ctx, .frag = frag };
    CodedBitstreamH2645Context *common = lcbs_common(&j);
    uint64_t result;
    av_assert0(frag->data && frag->nb_units == 0);
    if (!vive_lcbs_split_fragment(frag->data, frag->data_size, (uintptr_t)&j, header,
                                  !!common->mp4, common->nal_length_size, AVERROR_INVALIDDATA, &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

bool ff_vive_lcbs_open_bits(uint64_t h, uint64_t *status)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    *status = init_get_bits8(&j->gb, j->unit->data, j->unit->data_size);
    return true;
}

bool ff_vive_lcbs_make_content(uint64_t h, uint64_t *status)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    *status = ff_cbs_alloc_unit_content(j->ctx, j->unit);
    return true;
}

bool ff_vive_lcbs_read(uint64_t h, uint64_t *status, uint64_t *count)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    LCEVCRawNAL *nal = j->unit->content;
    *status = cbs_lcevc_read_nal(j->ctx, &j->gb, nal, j->unit->type);
    *count = nal->process_block_list.nb_blocks;
    return true;
}

bool ff_vive_lcbs_read_type(uint64_t h, uint64_t i, uint64_t *kind)
{
    LCEVCRawNAL *nal = lcbs_unit(h)->unit->content;
    *kind = nal->process_block_list.blocks[i].payload_type;
    return true;
}

bool ff_vive_lcbs_borrow_encoded(uint64_t h, uint64_t i)
{
    CodedBitstreamUnit *unit = lcbs_unit(h)->unit;
    LCEVCRawNAL *nal = unit->content;
    LCEVCRawEncodedData *slice = nal->process_block_list.blocks[i].payload;
    slice->data_ref = av_buffer_ref(unit->data_ref);
    if (!slice->data_ref)
        return false;
    slice->data = unit->data + slice->header_size;
    return true;
}

static int cbs_lcevc_read_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    FFViveLCBSUnit j = { .ctx = ctx, .unit = unit };
    uint64_t result;
    if (!vive_lcbs_read_unit((uintptr_t)&j, unit->type, AVERROR(ENOSYS), AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

bool ff_vive_lcbs_write(uint64_t h, uint64_t *status)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    *status = cbs_lcevc_write_nal(j->ctx, j->pb, j->unit->content, j->unit->type);
    return true;
}

bool ff_vive_lcbs_unknown(uint64_t h)
{
    FFViveLCBSUnit *j = lcbs_unit(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "Write unimplemented for NAL unit type %"PRIu32".\n", j->unit->type);
    return true;
}

static int cbs_lcevc_write_nal_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, PutBitContext *pb)
{
    FFViveLCBSUnit j = { .ctx = ctx, .unit = unit, .pb = pb };
    uint64_t result;
    if (!vive_lcbs_write_unit((uintptr_t)&j, unit->type, AVERROR_PATCHWELCOME, &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}
