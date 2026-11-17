/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg MLP parser, copyright 2007 Ian Caulfield. */
#include "mlp_parser.h"

typedef struct MLPParseContext {
    ParseContext pc;
    uint64_t sync, left, substreams;
} MLPParseContext;

typedef struct MLPParseCall {
    AVCodecParserContext *s;
    AVCodecContext *avctx;
    MLPParseContext *mp;
    const uint8_t *input, *packet;
    int size, packet_size;
} MLPParseCall;

static av_cold int mlp_init(AVCodecParserContext *s)
{
    ff_mlp_init_crc();
    return 0;
}

bool ff_vive_mlp_combine(uint64_t ctx, uint64_t boundary, uint64_t *status, uint64_t *size)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    j->packet = j->input;
    j->packet_size = j->size;
    *status = (int64_t)ff_combine_frame(&j->mp->pc, (int)boundary, &j->packet, &j->packet_size);
    *size = j->packet_size;
    return true;
}

bool ff_vive_mlp_rolling(uint64_t ctx, uint64_t value)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    j->mp->pc.state = value;
    return true;
}

bool ff_vive_mlp_restore(uint64_t ctx, uint64_t *size, uint64_t *first, uint64_t *second)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    ParseContext *pc = &j->mp->pc;
    if (pc->overread > 0) {
        if (!vive_mlp_overread(pc->buffer, pc->buffer_size, pc->index, pc->overread_index, pc->overread))
            return false;
        pc->index += pc->overread;
        pc->overread_index += pc->overread;
        pc->overread = 0;
    }
    *size = pc->index;
    *first = pc->index > 0 ? pc->buffer[0] : 0;
    *second = pc->index > 1 ? pc->buffer[1] : 0;
    return true;
}

bool ff_vive_mlp_combine_warning(uint64_t ctx)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    av_log(j->avctx, AV_LOG_WARNING, "ff_combine_frame failed\n");
    return true;
}

bool ff_vive_mlp_parity_warning(uint64_t ctx)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    av_log(j->avctx, AV_LOG_INFO, "mlpparse: Parity check failed.\n");
    return true;
}

bool ff_vive_mlp_parser_major(uint64_t ctx, uint64_t *code, uint64_t *kind, uint64_t *bits, uint64_t *rate,
                              uint64_t *frame, uint64_t *channels2, uint64_t *mlp, uint64_t *first, uint64_t *second,
                              uint64_t *vbr, uint64_t *peak, uint64_t *streams)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    GetBitContext gb;
    MLPHeaderInfo h = { 0 };
    init_get_bits(&gb, j->packet + 4, (j->packet_size - 4) << 3);
    *code = (int64_t)ff_mlp_read_major_sync(j->avctx, &h, &gb);
    *kind = h.stream_type;
    *bits = h.group1_bits;
    *rate = h.group1_samplerate;
    *frame = h.access_unit_size;
    *channels2 = h.channels_thd_stream2;
    *mlp = h.channel_layout_mlp;
    *first = h.channel_layout_thd_stream1;
    *second = h.channel_layout_thd_stream2;
    *vbr = h.is_vbr;
    *peak = h.peak_bitrate;
    *streams = h.num_substreams;
    return true;
}

bool ff_vive_mlp_parser_metadata(uint64_t ctx, uint64_t bits, uint64_t wide, uint64_t rate, uint64_t frame,
                                 uint64_t layout, uint64_t cbr, uint64_t peak)
{
    MLPParseCall *j = (void *)(uintptr_t)ctx;
    AVCodecContext *avctx = j->avctx;
    j->s->key_frame = 1;
    avctx->bits_per_raw_sample = bits;
    avctx->sample_fmt = wide ? AV_SAMPLE_FMT_S32 : AV_SAMPLE_FMT_S16;
    avctx->sample_rate = rate;
    avctx->frame_size = j->s->duration = frame;
    av_channel_layout_uninit(&avctx->ch_layout);
    av_channel_layout_from_mask(&avctx->ch_layout, layout);
    if (cbr)
        avctx->bit_rate = peak;
    return true;
}

static int mlp_parse(AVCodecParserContext *s, AVCodecContext *avctx, const uint8_t **out, int *out_size,
                     const uint8_t *buf, int size)
{
    MLPParseContext *mp = s->priv_data;
    MLPParseCall j = { s, avctx, mp, buf, buf, size, size };
    uint64_t used, output, valid;
    *out = NULL;
    *out_size = s->key_frame = 0;
    if (!vive_mlp_parser((uintptr_t)&j, buf, size, !!(s->flags & PARSER_FLAG_COMPLETE_FRAMES), mp->sync,
                         mp->left, mp->pc.index, mp->pc.state, &used, &output, &mp->sync, &mp->left))
        return AVERROR_INVALIDDATA;
    if (output) {
        if (!vive_mlp_packet((uintptr_t)&j, j.packet, (size_t)j.packet_size + AV_INPUT_BUFFER_PADDING_SIZE,
                             j.packet_size, mp->substreams, &valid, &mp->substreams))
            return AVERROR_INVALIDDATA;
        if (!valid) {
            mp->sync = 0;
            return 1;
        }
        *out = j.packet;
        *out_size = j.packet_size;
    }
    return (int)used;
}
