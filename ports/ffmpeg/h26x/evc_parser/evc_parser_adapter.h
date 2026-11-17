/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_evc_parser.h>

typedef struct FFViveEvcParser {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    EVCParserContext *ctx;
    const uint8_t *input[2];
    GetBitContext gb;
    EVCParserSliceHeader sh;
    const EVCParserSPS *sps;
} FFViveEvcParser;

static FFViveEvcParser *evcp(uint64_t job) { return (FFViveEvcParser *)(uintptr_t)job; }

bool ff_vive_evcp_begin(uint64_t job, uint64_t *read_extra)
{
    FFViveEvcParser *j = evcp(job);
    j->parser->picture_structure = AV_PICTURE_STRUCTURE_FRAME;
    j->parser->key_frame = 0;
    *read_extra = j->codec->extradata && !j->ctx->parsed_extradata;
    return true;
}

bool ff_vive_evcp_mark_extra(uint64_t job)
{
    evcp(job)->ctx->parsed_extradata = 1;
    return true;
}

bool ff_vive_evcp_bits(uint64_t job, uint64_t input, uint64_t offset, uint64_t n, uint64_t *status)
{
    FFViveEvcParser *j = evcp(job);
    int ret = init_get_bits8(&j->gb, j->input[input] + offset, n);
    if (ret >= 0)
        skip_bits_long(&j->gb, 16);
    *status = (uint32_t)ret;
    return true;
}

bool ff_vive_evcp_sps(uint64_t job, uint64_t *status)
{
    FFViveEvcParser *j = evcp(job);
    *status = (uint32_t)ff_evc_parse_sps(&j->gb, &j->ctx->ps);
    return true;
}
bool ff_vive_evcp_pps(uint64_t job, uint64_t *status)
{
    FFViveEvcParser *j = evcp(job);
    *status = (uint32_t)ff_evc_parse_pps(&j->gb, &j->ctx->ps);
    return true;
}
bool ff_vive_evcp_slice(uint64_t job, uint64_t kind, uint64_t *status)
{
    FFViveEvcParser *j = evcp(job);
    int ret = ff_evc_parse_slice_header(&j->gb, &j->sh, &j->ctx->ps, kind);
    if (ret >= 0) {
        const EVCParserPPS *pps = j->ctx->ps.pps[j->sh.slice_pic_parameter_set_id];
        j->sps = j->ctx->ps.sps[pps->pps_seq_parameter_set_id];
    }
    *status = (uint32_t)ret;
    return true;
}
bool ff_vive_evcp_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *crop, uint64_t *l,
                           uint64_t *r, uint64_t *t, uint64_t *b)
{
    const EVCParserSPS *s = evcp(job)->sps;
    *w = s->pic_width_in_luma_samples;  *h = s->pic_height_in_luma_samples;
    *crop = s->picture_cropping_flag;
    *l = s->picture_crop_left_offset;   *r = s->picture_crop_right_offset;
    *t = s->picture_crop_top_offset;    *b = s->picture_crop_bottom_offset;
    return true;
}
bool ff_vive_evcp_set_geometry(uint64_t job, uint64_t cw, uint64_t ch, uint64_t w, uint64_t h)
{
    AVCodecParserContext *p = evcp(job)->parser;
    p->coded_width = cw; p->coded_height = ch; p->width = w; p->height = h;
    return true;
}
bool ff_vive_evcp_picture(uint64_t job, uint64_t *type, uint64_t *profile, uint64_t *depth, uint64_t *chroma)
{
    FFViveEvcParser *j = evcp(job);
    *type = j->sh.slice_type; *profile = j->sps->profile_idc;
    *depth = j->sps->bit_depth_chroma_minus8; *chroma = j->sps->chroma_format_idc;
    return true;
}
bool ff_vive_evcp_set_picture(uint64_t job, uint64_t type, uint64_t profile, uint64_t format, uint64_t chroma, uint64_t key)
{
    static const enum AVPictureType types[] = {AV_PICTURE_TYPE_NONE, AV_PICTURE_TYPE_B, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_I};
    static const enum AVPixelFormat *const formats[] = {
        pix_fmts_8bit, pix_fmts_9bit, pix_fmts_10bit, pix_fmts_12bit, pix_fmts_14bit, pix_fmts_16bit
    };
    FFViveEvcParser *j = evcp(job);
    j->parser->pict_type = types[type];
    j->codec->profile = profile;
    j->parser->format = format < FF_ARRAY_ELEMS(formats) ? formats[format][chroma] : AV_PIX_FMT_NONE;
    j->parser->key_frame = key;
    return true;
}
bool ff_vive_evcp_timing(uint64_t job, uint64_t *vui, uint64_t *present, uint64_t *ticks, uint64_t *scale)
{
    const EVCParserSPS *s = evcp(job)->sps;
    *vui = s->vui_parameters_present_flag; *present = s->vui_parameters.timing_info_present_flag;
    *ticks = s->vui_parameters.num_units_in_tick; *scale = s->vui_parameters.time_scale;
    return true;
}
bool ff_vive_evcp_clear_rate(uint64_t job)
{
    evcp(job)->codec->framerate = (AVRational){0, 1};
    return true;
}
bool ff_vive_evcp_reduce_rate(uint64_t job, uint64_t ticks, uint64_t scale)
{
    AVRational *f = &evcp(job)->codec->framerate;
    av_reduce(&f->den, &f->num, ticks, scale, 1 << 30);
    return true;
}
bool ff_vive_evcp_poc(uint64_t job, uint64_t kind, uint64_t tid, uint64_t *status, uint64_t *number)
{
    FFViveEvcParser *j = evcp(job);
    *status = (uint32_t)ff_evc_derive_poc(&j->ctx->ps, &j->sh, &j->ctx->poc, kind, tid);
    *number = (uint32_t)j->ctx->poc.PicOrderCntVal;
    return true;
}
bool ff_vive_evcp_set_number(uint64_t job, uint64_t number)
{
    evcp(job)->parser->output_picture_number = (int32_t)number;
    return true;
}
bool ff_vive_evcp_report(uint64_t job, uint64_t msg, uint64_t detail)
{
    static const char *const messages[] = {
        "Invalid NAL unit size: (%d)\n", "Invalid NAL unit header\n", "Invalid NAL unit type: (%d)\n",
        "SPS parsing error\n", "PPS parsing error\n", "Slice header parsing error\n", "Parsing of NAL unit failed\n",
        "evcC %d too short\n", "The length in bytes of the NALUnitLenght field in a EVC video stream has unsupported value of %d\n",
        "Invalid NAL unit size in extradata.\n"
    };
    av_log(evcp(job)->codec, AV_LOG_ERROR, messages[msg], (int32_t)detail);
    return true;
}
bool ff_vive_evcp_release(uint64_t job)
{
    ff_evc_ps_free(&evcp(job)->ctx->ps);
    return true;
}

static int evc_parse(AVCodecParserContext *s, AVCodecContext *avctx, const uint8_t **out,
                     int *out_size, const uint8_t *buf, int size)
{
    FFViveEvcParser j = { .parser = s, .codec = avctx, .ctx = s->priv_data,
                          .input = { buf, avctx->extradata } };
    size_t packet = size > 0 ? (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    size_t extra = avctx->extradata && avctx->extradata_size > 0
                 ? (size_t)avctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    uint64_t keep;
    if (!vive_evc_parser_frame(buf, packet, avctx->extradata, extra, (uintptr_t)&j,
                               (uint32_t)size, (uint32_t)avctx->extradata_size, &keep))
        keep = 0;
    *out = keep ? buf : NULL;
    *out_size = keep ? size : 0;
    return size;
}

static av_cold void evc_parser_close(AVCodecParserContext *s)
{
    FFViveEvcParser j = { .ctx = s->priv_data };
    vive_evc_parser_close((uintptr_t)&j);
}
