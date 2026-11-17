/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg HEVC parser ABI, copyright 2012–2013 Guillaume Martres.
 */
#ifdef VIVE_HEVC_PARSER_LOCAL
#include VIVE_HEVC_PARSER_LOCAL
#else
#include <vive_hevc_parser.h>
#endif

#include <h26x_bit_context.h>

typedef struct HEVCParseJob {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    HEVCParserContext *ctx;
    const uint8_t *original, *buf;
    int size;
    const uint8_t **out;
    int *out_size;
    H2645NAL *nal;
    const HEVCPPS *pps;
} HEVCParseJob;

static inline HEVCParseJob *hevc_job(uint64_t job)
{
    return (HEVCParseJob *)(uintptr_t)job;
}

static int hevc_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                      const uint8_t **poutbuf, int *poutbuf_size,
                      const uint8_t *buf, int buf_size)
{
    HEVCParseJob job = { .parser = s, .codec = avctx, .ctx = s->priv_data,
                         .original = buf, .buf = buf, .size = buf_size,
                         .out = poutbuf, .out_size = poutbuf_size };
    uint64_t consumed;

    if (vive_hevc_parse_packet(buf, buf_size, (uintptr_t)&job, &consumed))
        return (int)(int64_t)consumed;
    *poutbuf = NULL;
    *poutbuf_size = 0;
    return AVERROR_INVALIDDATA;
}

bool ff_vive_hevc_parser_state(uint64_t job, uint64_t *extra, uint64_t *parsed,
                              uint64_t *complete, uint64_t *window, uint64_t *active)
{
    HEVCParseJob *j = hevc_job(job);
    *extra = j->codec->extradata != NULL;
    *parsed = j->ctx->parsed_extradata;
    *complete = j->parser->flags & PARSER_FLAG_COMPLETE_FRAMES;
    *window = j->ctx->pc.state64;
    *active = j->ctx->pc.frame_start_found;
    return true;
}

bool ff_vive_hevc_parser_extra(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    AVCodecContext *codec = j->codec;
    HEVCParserContext *ctx = j->ctx;
    ff_hevc_decode_extradata(codec->extradata, codec->extradata_size, &ctx->ps, &ctx->sei,
                             &ctx->is_avc, &ctx->nal_length_size, codec->err_recognition, 1, codec);
    ctx->parsed_extradata = 1;
    return true;
}

bool ff_vive_hevc_parser_scan(uint64_t job, uint64_t window, uint64_t active)
{
    ParseContext *pc = &hevc_job(job)->ctx->pc;
    pc->state64 = window;
    pc->frame_start_found = active;
    return true;
}

bool ff_vive_hevc_parser_combine(uint64_t job, uint64_t next, uint64_t *failed,
                                uint64_t *current, uint64_t *original)
{
    HEVCParseJob *j = hevc_job(job);
    *failed = ff_combine_frame(&j->ctx->pc, (int)(int64_t)next, &j->buf, &j->size) < 0;
    *current = (int64_t)j->size;
    *original = j->buf == j->original;
    return true;
}

bool ff_vive_hevc_parser_publish(uint64_t job, uint64_t present)
{
    HEVCParseJob *j = hevc_job(job);
    *j->out = present ? j->buf : NULL;
    *j->out_size = present ? j->size : 0;
    return true;
}

bool ff_vive_hevc_parser_defaults(uint64_t job, uint64_t pict, uint64_t key, uint64_t structure)
{
    AVCodecParserContext *s = hevc_job(job)->parser;
    s->pict_type = pict;
    s->key_frame = key;
    s->picture_structure = structure;
    return true;
}

bool ff_vive_hevc_parser_reset_sei(uint64_t job)
{
    ff_hevc_reset_sei(&hevc_job(job)->ctx->sei);
    return true;
}

bool ff_vive_hevc_parser_split(uint64_t job, uint64_t *error, uint64_t *count)
{
    HEVCParseJob *j = hevc_job(job);
    HEVCParserContext *ctx = j->ctx;
    int flags = H2645_FLAG_SMALL_PADDING | (ctx->is_avc ? H2645_FLAG_IS_NALFF : 0);
    *error = (int64_t)ff_h2645_packet_split(&ctx->pkt, j->buf, j->size, j->codec,
                                            ctx->nal_length_size, AV_CODEC_ID_HEVC, flags);
    *count = ctx->pkt.nb_nals;
    return true;
}

bool ff_vive_hevc_parser_nal(uint64_t job, uint64_t index, uint64_t *kind, uint64_t *layer,
                            uint64_t *temporal, uint64_t *timing)
{
    HEVCParseJob *j = hevc_job(job);
    j->nal = &j->ctx->pkt.nals[index];
    *kind = j->nal->type;
    *layer = j->nal->nuh_layer_id;
    *temporal = j->nal->temporal_id;
    *timing = j->ctx->sei.picture_timing.picture_struct;
    return true;
}

bool ff_vive_hevc_parser_vps(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    ff_hevc_decode_nal_vps(&j->nal->gb, j->codec, &j->ctx->ps);
    return true;
}

bool ff_vive_hevc_parser_sps(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    ff_hevc_decode_nal_sps(&j->nal->gb, j->codec, &j->ctx->ps, j->nal->nuh_layer_id, 1);
    return true;
}

bool ff_vive_hevc_parser_pps(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    ff_hevc_decode_nal_pps(&j->nal->gb, j->codec, &j->ctx->ps);
    return true;
}

bool ff_vive_hevc_parser_sei(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    ff_hevc_decode_nal_sei(&j->nal->gb, j->codec, &j->ctx->sei, &j->ctx->ps, j->nal->type);
    return true;
}

bool ff_vive_hevc_parser_repeat(uint64_t job, uint64_t count)
{
    hevc_job(job)->parser->repeat_pict = count;
    return true;
}

bool ff_vive_hevc_parser_structure(uint64_t job, uint64_t value)
{
    AVCodecParserContext *s = hevc_job(job)->parser;
    s->picture_structure = value;
    s->field_order = value;
    return true;
}

bool ff_vive_hevc_parser_key(uint64_t job)
{
    hevc_job(job)->parser->key_frame = 1;
    return true;
}

bool ff_vive_hevc_parser_slice(uint64_t job, uint64_t kind, uint64_t temporal,
                               uint64_t timing, uint64_t *outcome)
{
    GetBitContext *gb = &hevc_job(job)->nal->gb;
    FFViveH26xBits input = ff_vive_h26x_bits(gb);
    uint64_t pos = input.pos;
    if (!vive_hevc_slice_syntax(input.data, input.bytes, job, kind, temporal, timing,
                                input.limit, (uint32_t)AVERROR_INVALIDDATA, input.pos, &pos, outcome))
        return false;
    ff_vive_h26x_at(gb, pos);
    return true;
}

bool ff_vive_hevc_parser_lookup(uint64_t job, uint64_t id, uint64_t *exists)
{
    HEVCParseJob *j = hevc_job(job);
    j->pps = j->ctx->ps.pps_list[id];
    *exists = j->pps != NULL;
    return true;
}

bool ff_vive_hevc_parser_geometry(uint64_t job, uint64_t *width, uint64_t *height,
                                 uint64_t *left, uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    const HEVCSPS *sps = hevc_job(job)->pps->sps;
    const HEVCWindow *window = &sps->output_window;
    *width = sps->width;
    *height = sps->height;
    *left = window->left_offset;
    *right = window->right_offset;
    *top = window->top_offset;
    *bottom = window->bottom_offset;
    return true;
}

bool ff_vive_hevc_parser_set_geometry(uint64_t job, uint64_t width, uint64_t height)
{
    HEVCParseJob *j = hevc_job(job);
    const HEVCSPS *sps = j->pps->sps;
    j->parser->coded_width = sps->width;
    j->parser->coded_height = sps->height;
    j->parser->width = width;
    j->parser->height = height;
    j->parser->format = sps->pix_fmt;
    j->codec->profile = sps->ptl.general_ptl.profile_idc;
    j->codec->level = sps->ptl.general_ptl.level_idc;
    return true;
}

bool ff_vive_hevc_parser_timing(uint64_t job, uint64_t *has_vps, uint64_t *vnum,
                               uint64_t *vden, uint64_t *has_sps, uint64_t *snum, uint64_t *sden)
{
    const HEVCSPS *sps = hevc_job(job)->pps->sps;
    const HEVCVPS *vps = sps->vps;
    *has_vps = vps->vps_timing_info_present_flag;
    *vnum = vps->vps_num_units_in_tick;
    *vden = vps->vps_time_scale;
    *has_sps = sps->vui.vui_timing_info_present_flag;
    *snum = sps->vui.vui_num_units_in_tick;
    *sden = sps->vui.vui_time_scale;
    return true;
}

bool ff_vive_hevc_parser_rate(uint64_t job, uint64_t num, uint64_t den)
{
    AVRational *rate = &hevc_job(job)->codec->framerate;
    av_reduce(&rate->den, &rate->num, num, den, 1 << 30);
    return true;
}

bool ff_vive_hevc_parser_placement(uint64_t job, uint64_t *dependent,
                                  uint64_t *ctb_width, uint64_t *ctb_height)
{
    const HEVCPPS *pps = hevc_job(job)->pps;
    *dependent = pps->dependent_slice_segments_enabled_flag;
    *ctb_width = pps->sps->ctb_width;
    *ctb_height = pps->sps->ctb_height;
    return true;
}

bool ff_vive_hevc_parser_flags(uint64_t job, uint64_t *extra, uint64_t *output,
                              uint64_t *plane, uint64_t *bits, uint64_t *previous)
{
    HEVCParseJob *j = hevc_job(job);
    const HEVCPPS *pps = j->pps;
    *extra = pps->num_extra_slice_header_bits;
    *output = pps->output_flag_present_flag;
    *plane = pps->sps->separate_colour_plane;
    *bits = pps->sps->log2_max_poc_lsb;
    *previous = (int64_t)j->ctx->pocTid0;
    return true;
}

bool ff_vive_hevc_parser_type(uint64_t job, uint64_t value)
{
    hevc_job(job)->parser->pict_type = value;
    return true;
}

bool ff_vive_hevc_parser_poc(uint64_t job, uint64_t poc, uint64_t update)
{
    HEVCParseJob *j = hevc_job(job);
    j->parser->output_picture_number = j->ctx->poc = (int)(int64_t)poc;
    if (update)
        j->ctx->pocTid0 = j->ctx->poc;
    return true;
}

bool ff_vive_hevc_parser_bad_pps(uint64_t job, uint64_t value)
{
    av_log(hevc_job(job)->codec, AV_LOG_ERROR, "PPS id out of range: %d\n", (int)value);
    return true;
}

bool ff_vive_hevc_parser_bad_address(uint64_t job, uint64_t value)
{
    av_log(hevc_job(job)->codec, AV_LOG_ERROR, "Invalid slice segment address: %u.\n", (unsigned)value);
    return true;
}

bool ff_vive_hevc_parser_bad_type(uint64_t job, uint64_t value)
{
    av_log(hevc_job(job)->codec, AV_LOG_ERROR, "Unknown slice type: %d.\n", (int)value);
    return true;
}

bool ff_vive_hevc_parser_missing(uint64_t job)
{
    HEVCParseJob *j = hevc_job(job);
    av_log(j->codec, AV_LOG_ERROR, "missing picture in access unit with size %d\n", j->size);
    return true;
}
