/* SPDX-License-Identifier: LGPL-2.1-or-later
 * AMR audio parser. Copyright (c) 2021 Paul B Mahol.
 */
#ifdef VIVE_AMR_PARSER_LOCAL
#include VIVE_AMR_PARSER_LOCAL
#else
#include <vive_amr_parser.h>
#endif

enum { AMR_NEXT = 0, AMR_DURATION = 8, AMR_BIT_RATE = 16, AMR_STATE_SIZE = 56 };

typedef struct AMRParseContext {
    ParseContext pc;
    uint8_t state[AMR_STATE_SIZE];
} AMRParseContext;

static int amr_parse(AVCodecParserContext *s1, AVCodecContext *avctx,
                     const uint8_t **poutbuf, int *poutbuf_size,
                     const uint8_t *buf, int buf_size)
{
    AMRParseContext *s = s1->priv_data;
    const int complete = s1->flags & PARSER_FLAG_COMPLETE_FRAMES;
    const int wide = avctx->codec_id == AV_CODEC_ID_AMR_WB;
    int next;

    *poutbuf_size = 0;
    *poutbuf = NULL;
    if (!avctx->ch_layout.nb_channels) {
        av_channel_layout_uninit(&avctx->ch_layout);
        avctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    }
    if (!vive_amr_packet(buf, buf_size, wide, avctx->ch_layout.nb_channels, complete,
                         (int64_t)END_NOT_FOUND, avctx->bit_rate, s->state, sizeof(s->state)))
        return buf_size;
    next = (int)AV_RL64(s->state + AMR_NEXT);
    if (!complete) {
        avctx->bit_rate = AV_RL64(s->state + AMR_BIT_RATE);
        if (ff_combine_frame(&s->pc, next, &buf, &buf_size) < 0)
            return buf_size;
    }
    s1->duration = AV_RL64(s->state + AMR_DURATION);
    *poutbuf = buf;
    *poutbuf_size = buf_size;
    return next;
}
