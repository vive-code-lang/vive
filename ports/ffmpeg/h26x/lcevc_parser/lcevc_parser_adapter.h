/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_lcevc_parser.h>

typedef struct FFViveLCEVCParser {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    LCEVCParserContext *ctx;
    const uint8_t *data;
    int size;
    const uint8_t **output;
    int *output_size;
} FFViveLCEVCParser;

static FFViveLCEVCParser *lcep(uint64_t handle)
{
    return (FFViveLCEVCParser *)(uintptr_t)handle;
}

bool ff_vive_lcep_profile(uint64_t h, uint64_t profile, uint64_t level)
{
    lcep(h)->codec->profile = profile;
    lcep(h)->codec->level = level;
    return true;
}

bool ff_vive_lcep_format(uint64_t h, uint64_t depth, uint64_t chroma)
{
    lcep(h)->parser->format = pix_fmts[depth][chroma];
    return true;
}

bool ff_vive_lcep_size(uint64_t h, uint64_t width, uint64_t height)
{
    lcep(h)->parser->width = width;
    lcep(h)->parser->height = height;
    return true;
}

bool ff_vive_lcep_configure(uint64_t h, uint64_t lvcc, uint64_t width)
{
    LCEVCParserContext *ctx = lcep(h)->ctx;
    ctx->parsed_extradata = 1;
    ctx->is_lvcc = lvcc;
    ctx->nal_length_size = width;
    return true;
}

bool ff_vive_lcep_boundary(uint64_t h, uint64_t *offset)
{
    FFViveLCEVCParser *j = lcep(h);
    ParseContext *pc = &j->ctx->pc;
    uint64_t window, active;
    if (!vive_lcevc_frame_end(j->data, j->size, pc->state, pc->frame_start_found,
                              &window, &active, offset))
        return false;
    pc->state = window;
    pc->frame_start_found = active;
    return true;
}

bool ff_vive_lcep_combine(uint64_t h, uint64_t offset, uint64_t *failed, uint64_t *current)
{
    FFViveLCEVCParser *j = lcep(h);
    *failed = ff_combine_frame(&j->ctx->pc, (int)(int64_t)offset, &j->data, &j->size) < 0;
    *current = j->size;
    return true;
}

bool ff_vive_lcep_defaults(uint64_t h)
{
    AVCodecParserContext *s = lcep(h)->parser;
    s->pict_type = AV_PICTURE_TYPE_NONE;
    s->key_frame = 0;
    s->picture_structure = AV_PICTURE_STRUCTURE_UNKNOWN;
    return true;
}

bool ff_vive_lcep_split(uint64_t h, uint64_t *error, uint64_t *count)
{
    FFViveLCEVCParser *j = lcep(h);
    LCEVCParserContext *ctx = j->ctx;
    int flags = (H2645_FLAG_IS_NALFF * !!ctx->is_lvcc) | H2645_FLAG_SMALL_PADDING;
    *error = ff_h2645_packet_split(&ctx->pkt, j->data, j->size, j->codec,
                                   ctx->nal_length_size, AV_CODEC_ID_LCEVC, flags);
    *count = ctx->pkt.nb_nals;
    return true;
}

bool ff_vive_lcep_kind(uint64_t h, uint64_t index, uint64_t *kind)
{
    *kind = lcep(h)->ctx->pkt.nals[index].type;
    return true;
}

bool ff_vive_lcep_key(uint64_t h)
{
    lcep(h)->parser->key_frame = 1;
    return true;
}

static int parse_nal_unit(AVCodecParserContext *s, AVCodecContext *avctx, const H2645NAL *nal)
{
    FFViveLCEVCParser job = { .parser = s, .codec = avctx };
    uint64_t result;
    size_t physical = (size_t)nal->size + AV_INPUT_BUFFER_PADDING_SIZE;
    int max_reader_bytes = (INT_MAX - FFMAX(7, AV_INPUT_BUFFER_PADDING_SIZE * 8) - 1) / 8;
    if (!vive_lcevc_metadata(nal->data, physical, nal->size, (uintptr_t)&job, max_reader_bytes,
                             AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &result))
        return AVERROR_BUG;
    return (int)(int64_t)result;
}

bool ff_vive_lcep_unit(uint64_t h, uint64_t index)
{
    FFViveLCEVCParser *j = lcep(h);
    parse_nal_unit(j->parser, j->codec, &j->ctx->pkt.nals[index]);
    return true;
}

bool ff_vive_lcep_output(uint64_t h, uint64_t available)
{
    FFViveLCEVCParser *j = lcep(h);
    *j->output = available ? j->data : NULL;
    *j->output_size = available ? j->size : 0;
    return true;
}

static int lcevc_parse(AVCodecParserContext *s, AVCodecContext *avctx,
                       const uint8_t **out, int *size, const uint8_t *src, int len)
{
    LCEVCParserContext *ctx = s->priv_data;
    FFViveLCEVCParser job = { s, avctx, ctx, src, len, out, size };
    uint64_t consumed;
    if (!vive_lcevc_parser(avctx->extradata, avctx->extradata_size, (uintptr_t)&job, len,
                           ctx->parsed_extradata, !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES),
                           ctx->nal_length_size, &consumed))
        return AVERROR_BUG;
    return (int)(int64_t)consumed;
}
