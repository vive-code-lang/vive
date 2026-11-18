/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool wmp_splicing(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    avpriv_request_sample(s->avctx, "Bitstream splicing");
    return true;
}

bool wmp_missing(uint64_t raw, uint64_t previous, uint64_t serial)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    av_log(s->avctx, AV_LOG_ERROR, "Packet loss detected! seq %x vs %x\n", (unsigned)previous, (unsigned)serial);
    return true;
}

bool wmp_overread(uint64_t raw, uint64_t count)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    av_log(s->avctx, AV_LOG_ERROR, "Overread %d\n", (int)count);
    return true;
}

bool wmp_short_buffer(uint64_t raw)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    avpriv_request_sample(s->avctx, "Too small input buffer");
    return true;
}

bool wmp_frame(uint64_t raw, uint64_t limit, uint64_t pos, uint64_t origin, uint64_t loss,
               uint64_t *next, uint64_t *failed, uint64_t *result)
{
    WmallDecodeCtx *s = (WmallDecodeCtx *)(uintptr_t)raw;
    init_get_bits(&s->gb, s->frame_data, limit);
    skip_bits_long(&s->gb, pos);
    s->frame_offset = origin;
    s->packet_loss = loss;
    *result = (uint64_t)(int64_t)decode_frame(s);
    *next = get_bits_count(&s->gb);
    *failed = s->packet_loss;
    return true;
}

static int decode_packet(AVCodecContext *ctx, AVFrame *out, int *got, AVPacket *packet)
{
    WmallDecodeCtx *s = ctx->priv_data;
    uint64_t status, publish;
    s->frame->nb_samples = 0;
    if (!vive_wmall_packet((uintptr_t)s, packet->data, packet->size ? packet->size + AV_INPUT_BUFFER_PADDING_SIZE : 0,
        s->frame_data, s->max_frame_size + AV_INPUT_BUFFER_PADDING_SIZE, WMALL_BYTES(s->vive_packet),
        packet->size, ctx->block_align, s->max_frame_size, s->len_prefix, s->log2_frame_size,
        (uint64_t)(int64_t)AVERROR_INVALIDDATA, &status, &publish))
        return AVERROR_INVALIDDATA;
    if (publish) {
        *got = s->frame->nb_samples > 0;
        av_frame_move_ref(out, s->frame);
    }
    return (int)(int64_t)status;
}

static av_cold void flush(AVCodecContext *ctx)
{
    WmallDecodeCtx *s = ctx->priv_data;
    av_assert0(vive_wmall_flush(WMALL_BYTES(s->vive_packet)));
    s->cdlms[0][0].order = 0;
    s->frame->nb_samples = 0;
}
