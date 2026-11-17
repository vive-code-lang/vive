/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_parser.h>

typedef struct FFViveVVCParser {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    VVCParserContext *ctx;
    PuInfo info;
    const uint8_t *data;
    int size;
    const uint8_t **output;
    int *output_size;
} FFViveVVCParser;

static FFViveVVCParser *vvcp(uint64_t handle)
{
    return (FFViveVVCParser *)(uintptr_t)handle;
}

bool ff_vive_vvcp_header_kind(uint64_t h, uint64_t i, uint64_t *type)
{
    const H266RawNALUnitHeader *nal = vvcp(h)->ctx->picture_unit.units[i].content;
    *type = nal ? nal->nal_unit_type : UINT8_MAX;
    return true;
}

bool ff_vive_vvcp_unit_kind(uint64_t h, uint64_t i, uint64_t *type)
{
    *type = vvcp(h)->ctx->picture_unit.units[i].type;
    return true;
}

bool ff_vive_vvcp_style(uint64_t h, uint64_t i, uint64_t *style)
{
    const H266RawSlice *slice = vvcp(h)->ctx->picture_unit.units[i].content;
    *style = slice->header.sh_slice_type;
    return true;
}

bool ff_vive_vvcp_ph(uint64_t h, uint64_t i)
{
    FFViveVVCParser *j = vvcp(h);
    const H266RawPH *ph = j->ctx->picture_unit.units[i].content;
    j->info.ph = &ph->ph_picture_header;
    return true;
}

bool ff_vive_vvcp_slice(uint64_t h, uint64_t i, uint64_t *embedded)
{
    FFViveVVCParser *j = vvcp(h);
    j->info.slice = j->ctx->picture_unit.units[i].content;
    *embedded = j->info.slice->header.sh_picture_header_in_slice_header_flag;
    return true;
}

bool ff_vive_vvcp_embedded(uint64_t h)
{
    PuInfo *info = &vvcp(h)->info;
    info->ph = &info->slice->header.sh_picture_header;
    return true;
}

bool ff_vive_vvcp_has_header(uint64_t h, uint64_t *found)
{
    *found = vvcp(h)->info.ph != NULL;
    return true;
}

bool ff_vive_vvcp_pps(uint64_t h, uint64_t *id, uint64_t *available)
{
    FFViveVVCParser *j = vvcp(h);
    const CodedBitstreamH266Context *h266 = j->ctx->cbc->priv_data;
    *id = j->info.ph->ph_pic_parameter_set_id;
    j->info.pps = h266->pps[*id];
    *available = j->info.pps != NULL;
    return true;
}

bool ff_vive_vvcp_sps(uint64_t h, uint64_t *id, uint64_t *available)
{
    FFViveVVCParser *j = vvcp(h);
    const CodedBitstreamH266Context *h266 = j->ctx->cbc->priv_data;
    *id = j->info.pps->pps_seq_parameter_set_id;
    j->info.sps = h266->sps[*id];
    *available = j->info.sps != NULL;
    return true;
}

bool ff_vive_vvcp_log(uint64_t h, uint64_t event, uint64_t id)
{
    AVCodecContext *c = vvcp(h)->codec;
    switch (event) {
    case 0: av_log(c, AV_LOG_ERROR, "can't find picture header in picture unit.\n"); break;
    case 1: av_log(c, AV_LOG_ERROR, "can't find slice in picture unit.\n"); break;
    case 2: av_log(c, AV_LOG_ERROR, "PPS id %d is not available.\n", (int)id); break;
    case 3: av_log(c, AV_LOG_ERROR, "SPS id %d is not available.\n", (int)id); break;
    case 4: av_log(c, AV_LOG_ERROR, "Failed to parse picture unit.\n"); break;
    case 5: av_log(c, AV_LOG_WARNING, "Failed to parse extradata.\n"); break;
    }
    return true;
}

bool ff_vive_vvcp_order_fields(uint64_t h, uint64_t *bits, uint64_t *low, uint64_t *kind,
                               uint64_t *present, uint64_t *cycle, uint64_t *layer,
                               uint64_t *tid, uint64_t *nonref)
{
    const PuInfo *info = &vvcp(h)->info;
    const H266RawNALUnitHeader *n = &info->slice->header.nal_unit_header;
    *bits = info->sps->sps_log2_max_pic_order_cnt_lsb_minus4 + 4;
    *low = info->ph->ph_pic_order_cnt_lsb;
    *kind = n->nal_unit_type;
    *present = info->ph->ph_poc_msb_cycle_present_flag;
    *cycle = info->ph->ph_poc_msb_cycle_val;
    *layer = n->nuh_layer_id;
    *tid = n->nuh_temporal_id_plus1;
    *nonref = info->ph->ph_non_ref_pic_flag;
    return true;
}

bool ff_vive_vvcp_previous(uint64_t h, uint64_t *layer, uint64_t *previous, uint64_t *anchor)
{
    const AuDetector *d = &vvcp(h)->ctx->au_detector;
    *layer = d->prev_layer_id;
    *previous = (uint32_t)d->prev_poc;
    *anchor = (uint32_t)d->prev_tid0_poc;
    return true;
}

bool ff_vive_vvcp_store_order(uint64_t h, uint64_t layer, uint64_t poc, uint64_t anchor)
{
    AuDetector *d = &vvcp(h)->ctx->au_detector;
    d->prev_layer_id = layer;
    d->prev_poc = (int32_t)poc;
    d->prev_tid0_poc = (int32_t)anchor;
    return true;
}

bool ff_vive_vvcp_geometry(uint64_t h, uint64_t *w, uint64_t *height, uint64_t *left,
                           uint64_t *right, uint64_t *top, uint64_t *bottom, uint64_t *depth, uint64_t *chroma)
{
    const PuInfo *info = &vvcp(h)->info;
    *w = info->pps->pps_pic_width_in_luma_samples;
    *height = info->pps->pps_pic_height_in_luma_samples;
    *left = info->pps->pps_conf_win_left_offset;
    *right = info->pps->pps_conf_win_right_offset;
    *top = info->pps->pps_conf_win_top_offset;
    *bottom = info->pps->pps_conf_win_bottom_offset;
    *depth = info->sps->sps_bitdepth_minus8;
    *chroma = info->sps->sps_chroma_format_idc;
    return true;
}

bool ff_vive_vvcp_metadata(uint64_t h, uint64_t style, uint64_t key, uint64_t format,
                           uint64_t width, uint64_t height)
{
    FFViveVVCParser *j = vvcp(h);
    const H266RawSPS *sps = j->info.sps;
    static const enum AVPictureType types[] = { AV_PICTURE_TYPE_B, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_I };
    j->parser->pict_type = types[style];
    j->parser->format = !format ? AV_PIX_FMT_NONE :
                        format <= 4 ? pix_fmts_8bit[format - 1] : pix_fmts_10bit[format - 5];
    j->parser->picture_structure = AV_PICTURE_STRUCTURE_FRAME;
    j->parser->key_frame = key;
    j->parser->coded_width = j->info.pps->pps_pic_width_in_luma_samples;
    j->parser->coded_height = j->info.pps->pps_pic_height_in_luma_samples;
    j->parser->width = (int32_t)width;
    j->parser->height = (int32_t)height;
    j->codec->profile = sps->profile_tier_level.general_profile_idc;
    j->codec->level = sps->profile_tier_level.general_level_idc;
    j->codec->colorspace = sps->vui.vui_matrix_coeffs;
    j->codec->color_primaries = sps->vui.vui_colour_primaries;
    j->codec->color_trc = sps->vui.vui_transfer_characteristics;
    j->codec->color_range = sps->vui.vui_full_range_flag ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    return true;
}

bool ff_vive_vvcp_timing(uint64_t h, uint64_t *ptl, uint64_t *timing, uint64_t *num, uint64_t *den)
{
    const H266RawSPS *s = vvcp(h)->info.sps;
    *ptl = s->sps_ptl_dpb_hrd_params_present_flag;
    *timing = s->sps_timing_hrd_params_present_flag;
    *num = s->sps_general_timing_hrd_parameters.num_units_in_tick;
    *den = s->sps_general_timing_hrd_parameters.time_scale;
    return true;
}

bool ff_vive_vvcp_rate(uint64_t h, uint64_t num, uint64_t den)
{
    AVRational *r = &vvcp(h)->codec->framerate;
    av_reduce(&r->den, &r->num, num, den, 1 << 30);
    return true;
}

static AVPacket *vvcp_packet(FFViveVVCParser *j, uint64_t slot)
{
    return slot ? &j->ctx->last_au : &j->ctx->au;
}

bool ff_vive_vvcp_open(uint64_t h, uint64_t *status)
{
    *status = ff_cbs_init(&vvcp(h)->ctx->cbc, AV_CODEC_ID_VVC, NULL);
    return true;
}

bool ff_vive_vvcp_select(uint64_t h)
{
    CodedBitstreamContext *c = vvcp(h)->ctx->cbc;
    c->decompose_unit_types = decompose_unit_types;
    c->nb_decompose_unit_types = FF_ARRAY_ELEMS(decompose_unit_types);
    return true;
}

bool ff_vive_vvcp_release(uint64_t h, uint64_t slot)
{
    av_packet_unref(vvcp_packet(vvcp(h), slot));
    return true;
}

bool ff_vive_vvcp_free_fragment(uint64_t h)
{
    ff_cbs_fragment_free(&vvcp(h)->ctx->picture_unit);
    return true;
}

bool ff_vive_vvcp_close(uint64_t h)
{
    ff_cbs_close(&vvcp(h)->ctx->cbc);
    return true;
}

bool ff_vive_vvcp_free_pending(uint64_t h)
{
    av_freep(&vvcp(h)->ctx->pc.buffer);
    return true;
}

bool ff_vive_vvcp_extradata(uint64_t h, uint64_t *status)
{
    FFViveVVCParser *j = vvcp(h);
    j->ctx->parsed_extradata = 1;
    *status = ff_cbs_read_extradata_from_codec(j->ctx->cbc, &j->ctx->picture_unit, j->codec);
    return true;
}

bool ff_vive_vvcp_reset(uint64_t h)
{
    ff_cbs_fragment_reset(&vvcp(h)->ctx->picture_unit);
    return true;
}

bool ff_vive_vvcp_boundary(uint64_t h, uint64_t *offset)
{
    FFViveVVCParser *j = vvcp(h);
    ParseContext *pc = &j->ctx->pc;
    uint64_t window, started;
    if (!vive_vvc_frame_end(j->data, j->size, pc->state64, pc->frame_start_found,
                            &window, &started, offset))
        return false;
    pc->state64 = window;
    pc->frame_start_found = started;
    return true;
}

bool ff_vive_vvcp_combine(uint64_t h, uint64_t offset, uint64_t *failed, uint64_t *size, uint64_t *same)
{
    FFViveVVCParser *j = vvcp(h);
    const uint8_t *original = j->data;
    *failed = ff_combine_frame(&j->ctx->pc, (int)(int64_t)offset, &j->data, &j->size) < 0;
    *size = j->size;
    *same = j->data == original;
    return true;
}

bool ff_vive_vvcp_log_context(uint64_t h, uint64_t active)
{
    FFViveVVCParser *j = vvcp(h);
    j->ctx->cbc->log_ctx = active ? j->codec : NULL;
    return true;
}

bool ff_vive_vvcp_read(uint64_t h, uint64_t *status, uint64_t *count)
{
    FFViveVVCParser *j = vvcp(h);
    j->info = (PuInfo){ 0 };
    *status = ff_cbs_read(j->ctx->cbc, &j->ctx->picture_unit, NULL, j->data, j->size);
    *count = j->ctx->picture_unit.nb_units;
    return true;
}

bool ff_vive_vvcp_packet_size(uint64_t h, uint64_t slot, uint64_t *size)
{
    *size = vvcp_packet(vvcp(h), slot)->size;
    return true;
}

bool ff_vive_vvcp_append(uint64_t h)
{
    FFViveVVCParser *j = vvcp(h);
    AVPacket *p = &j->ctx->au;
    int at = p->size;
    if (av_grow_packet(p, j->size) < 0)
        return false;
    memcpy(p->data + at, j->data, j->size);
    return true;
}

bool ff_vive_vvcp_move(uint64_t h)
{
    VVCParserContext *c = vvcp(h)->ctx;
    av_packet_move_ref(&c->last_au, &c->au);
    return true;
}

bool ff_vive_vvcp_use_last(uint64_t h)
{
    FFViveVVCParser *j = vvcp(h);
    j->data = j->ctx->last_au.data;
    j->size = j->ctx->last_au.size;
    return true;
}

bool ff_vive_vvcp_clear_size(uint64_t h)
{
    vvcp(h)->size = 0;
    return true;
}

bool ff_vive_vvcp_output(uint64_t h, uint64_t available)
{
    FFViveVVCParser *j = vvcp(h);
    *j->output = available ? j->data : NULL;
    *j->output_size = available ? j->size : 0;
    return true;
}

static av_cold int vvc_parser_init(AVCodecParserContext *s)
{
    FFViveVVCParser j = { .ctx = s->priv_data };
    uint64_t result;
    if (!vive_vvc_parser_open((uintptr_t)&j, &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

static av_cold void vvc_parser_close(AVCodecParserContext *s)
{
    FFViveVVCParser j = { .ctx = s->priv_data };
    vive_vvc_parser_close((uintptr_t)&j);
}

static int vvc_parser_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                            const uint8_t **out, int *size, const uint8_t *src, int len)
{
    FFViveVVCParser j = { .parser = s, .codec = avctx, .ctx = s->priv_data, .data = src,
                           .size = len, .output = out, .output_size = size };
    uint64_t consumed;
    if (!vive_vvc_parser((uintptr_t)&j, len, avctx->extradata_size, j.ctx->parsed_extradata,
                         !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES), AVERROR_INVALIDDATA,
                         AVERROR(ENOMEM), &consumed))
        return AVERROR_BUG;
    return (int)(int64_t)consumed;
}
