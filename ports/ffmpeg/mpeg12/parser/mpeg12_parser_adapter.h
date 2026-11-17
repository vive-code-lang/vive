/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPEG12_PARSER_LOCAL
#include VIVE_MPEG12_PARSER_LOCAL
#else
#include "vive_mpeg12_parser.h"
#endif
#include "libavutil/bswap.h"

static int mpeg1_find_frame_end(ParseContext *pc, const uint8_t *buf, int size, AVCodecParserContext *s)
{
    uint64_t pos = 0, state = pc->state, field = pc->frame_start_found;
    uint64_t timestamp, result, fuzzy;
    do {
        vive_mpeg12_frame(buf, size, pos, state, field, &pos, &state, &field, &timestamp, &result, &fuzzy);
        if (timestamp && s)
            ff_fetch_timestamp(s, (int)result, 1, fuzzy);
    } while (timestamp);
    pc->state = state;
    pc->frame_start_found = field;
    return (int)result;
}

static void mpegvideo_extract_headers(AVCodecParserContext *s, AVCodecContext *c, const uint8_t *buf, int size)
{
    struct MpvParseContext *pc = s->priv_data;
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
    };
    int kind = c->codec_id == AV_CODEC_ID_MPEG1VIDEO ? 1 : c->codec_id == AV_CODEC_ID_MPEG2VIDEO ? 2 : 0;
    uint64_t fields[23] = {
        pc->width, pc->height, pc->frame_rate.num, pc->frame_rate.den, pc->progressive_sequence,
        kind, c->framerate.num, c->framerate.den, c->has_b_frames, s->pict_type,
        s->repeat_pict, s->picture_structure, s->field_order, c->bit_rate, c->rc_max_rate,
    };
    int dim_status = 0;
    uint64_t pos = 0, request;
    for (int i = 0; i < FF_ARRAY_ELEMS(fields); i++)
        fields[i] = av_le2ne64(fields[i]);
    do {
        int need_size = !c->width || !c->height || !c->coded_width || !c->coded_height;
        vive_mpeg12_headers(buf, size, (uint8_t *)fields, sizeof(fields), pos, need_size, &pos, &request);
        if (request)
            dim_status = ff_set_dimensions(c, av_le2ne64(fields[0]), av_le2ne64(fields[1]));
    } while (request);
    for (int i = 0; i < FF_ARRAY_ELEMS(fields); i++)
        fields[i] = av_le2ne64(fields[i]);
    pc->width = fields[0];
    pc->height = fields[1];
    pc->frame_rate = (AVRational){ fields[2], fields[3] };
    pc->progressive_sequence = fields[4];
    if (fields[5])
        c->codec_id = fields[5] == 1 ? AV_CODEC_ID_MPEG1VIDEO : AV_CODEC_ID_MPEG2VIDEO;
    c->framerate = (AVRational){ fields[6], fields[7] };
    c->has_b_frames = fields[8];
    s->pict_type = fields[9];
    s->repeat_pict = fields[10];
    s->picture_structure = fields[11];
    s->field_order = fields[12];
    c->bit_rate = fields[13];
    c->rc_max_rate = fields[14];
    if (fields[18]) {
        s->format = formats[fields[18]];
        s->width = pc->width;
        s->height = pc->height;
        s->coded_width = fields[21];
        s->coded_height = fields[22];
    }
    if (dim_status < 0)
        av_log(c, AV_LOG_ERROR, "Failed to set dimensions\n");
}
