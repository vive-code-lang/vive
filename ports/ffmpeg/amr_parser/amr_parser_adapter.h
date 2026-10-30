/* SPDX-License-Identifier: LGPL-2.1-or-later
 * AMR audio parser. Copyright (c) 2021 Paul B Mahol.
 */
#ifdef VIVE_AMR_PARSER_LOCAL
#include VIVE_AMR_PARSER_LOCAL
#else
#include <vive_amr_parser.h>
#endif

typedef struct AMRParseContext {
    ParseContext pc;
    uint64_t cumulated_size, block_count;
    uint64_t current_channel, carry;
} AMRParseContext;

static int amr_parse(AVCodecParserContext *s1, AVCodecContext *avctx,
                     const uint8_t **poutbuf, int *poutbuf_size,
                     const uint8_t *buf, int buf_size)
{
    AMRParseContext *s = s1->priv_data;
    const int complete = s1->flags & PARSER_FLAG_COMPLETE_FRAMES;
    const int wide = avctx->codec_id == AV_CODEC_ID_AMR_WB;
    uint64_t next, duration, rate;

    *poutbuf_size = 0;
    *poutbuf = NULL;
    if (!avctx->ch_layout.nb_channels) {
        av_channel_layout_uninit(&avctx->ch_layout);
        avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    }
    if (!vive_amr_frame_plan(buf, buf_size, wide, avctx->ch_layout.nb_channels,
                             s->current_channel, s->carry, complete, (int64_t)END_NOT_FOUND,
                             &next, &s->current_channel, &s->carry, &duration))
        return buf_size;
    if (!complete) {
        if ((int)next != END_NOT_FOUND &&
            vive_amr_running_rate(next, s->cumulated_size, s->block_count,
                                  &s->cumulated_size, &s->block_count, &rate))
            avctx->bit_rate = rate;
        if (ff_combine_frame(&s->pc, (int)next, &buf, &buf_size) < 0)
            return buf_size;
    }
    s1->duration = duration;
    *poutbuf = buf;
    *poutbuf_size = buf_size;
    return (int)next;
}
