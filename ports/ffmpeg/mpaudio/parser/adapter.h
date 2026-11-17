/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intreadwrite.h"
#include "parser_api.h"
#include "vive_mpa_header_observer.h"

typedef struct MpegAudioParseContext {
    ParseContext pc;
    uint8_t phase[13];
} MpegAudioParseContext;

static const enum AVCodecID mpa_families[] = {
    AV_CODEC_ID_NONE, AV_CODEC_ID_MP1, AV_CODEC_ID_MP2, AV_CODEC_ID_MP3, AV_CODEC_ID_MP3ADU
};

static unsigned mpa_parser_family(enum AVCodecID id)
{
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(mpa_families); i++)
        if (mpa_families[i] == id)
            return i;
    return FF_ARRAY_ELEMS(mpa_families);
}

static int mpegaudio_parse(AVCodecParserContext *parser, AVCodecContext *ctx,
                           const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    MpegAudioParseContext *s = parser->priv_data;
    uint8_t fields[48], published[24];
    uint64_t state, boundary, update, adu, keep;
    const int flush = !size;
    *out = NULL;
    *out_size = 0;
    if (!vive_mpa_parse_scan(VIVE_MPA_HEADER_OBSERVER, buf, size, s->phase, sizeof(s->phase), fields, sizeof(fields),
        published, sizeof(published), s->pc.state, mpa_parser_family(ctx->codec_id),
        ctx->bit_rate, parser->flags & PARSER_FLAG_COMPLETE_FRAMES, &state, &boundary, &update, &adu))
        return size;
    if (update) {
        ctx->codec_id = mpa_families[AV_RL32(published)];
        ctx->sample_rate = AV_RL32(published + 4);
        av_channel_layout_uninit(&ctx->ch_layout);
        av_channel_layout_default(&ctx->ch_layout, AV_RL32(published + 8));
        parser->duration = AV_RL32(published + 12);
        ctx->bit_rate = (int64_t)AV_RL64(published + 16);
    }
    if (adu) {
        avpriv_report_missing_feature(ctx, "MP3ADU full parser");
        return size;
    }
    s->pc.state = state;
    int next = boundary == UINT64_MAX ? END_NOT_FOUND : (int)boundary;
    if (ff_combine_frame(&s->pc, next, &buf, &size) < 0)
        return size;
    if (vive_mpa_parse_keep(buf, size, flush, &keep) && keep) {
        *out = buf;
        *out_size = size;
    }
    return next;
}
