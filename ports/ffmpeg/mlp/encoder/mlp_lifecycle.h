/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct { MLPEncodeContext *ctx; AVPacket *pkt; const AVFrame *frame; } MLPEFrame;

bool mlpe_store_last(uint64_t raw, uint64_t last)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->last_frames = last;
    return true;
}

bool mlpe_store_index(uint64_t raw, uint64_t index)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->frame_index = index;
    return true;
}

bool mlpe_key_packet(uint64_t raw)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->pkt->flags |= AV_PKT_FLAG_KEY;
    return true;
}

bool mlpe_reserve(uint64_t raw, uint64_t bytes, uint64_t *code)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *code = (uint64_t)(int64_t)ff_alloc_packet(j->ctx->avctx, j->pkt, bytes);
    return true;
}

bool mlpe_enqueue(uint64_t raw, uint64_t *code)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *code = (uint64_t)(int64_t)ff_af_queue_add(&j->ctx->afq, j->frame);
    return true;
}

bool mlpe_major_parameters(uint64_t raw, uint64_t stream)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    set_major_params(j->ctx, &j->ctx->s[stream]);
    return true;
}

bool mlpe_replay_major(uint64_t raw, uint64_t *status)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *status = (uint64_t)(int64_t)process_major_frame(j->ctx, &j->ctx->s[0]);
    return true;
}

bool mlpe_access_unit(uint64_t raw, uint64_t restart, uint64_t *bytes)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *bytes = write_access_unit(j->ctx, j->pkt->data, j->pkt->size, restart);
    return true;
}

bool mlpe_advance_timing(uint64_t raw, uint64_t samples)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->input_timing += samples;
    j->ctx->output_timing += samples;
    return true;
}

bool mlpe_add_frame(uint64_t raw, uint64_t shortfall, uint64_t samples)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->shorten_by = shortfall;
    j->ctx->next_major_frame_size += samples;
    j->ctx->next_major_number_of_frames++;
    return true;
}

bool mlpe_input_group(uint64_t raw, uint64_t stream)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    input_data(j->ctx, &j->ctx->s[stream], j->frame->extended_data, j->frame->nb_samples);
    return true;
}

bool mlpe_pending_size(uint64_t raw, uint64_t *frames)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *frames = j->ctx->next_major_number_of_frames;
    return true;
}

bool mlpe_analysis_shape(uint64_t raw, uint64_t frames, uint64_t subblocks)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->number_of_frames = frames;
    j->ctx->number_of_subblocks = subblocks;
    return true;
}

bool mlpe_reset_blocks(uint64_t raw, uint64_t stream, uint64_t index, uint64_t channels)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    MLPSubstream *s = &j->ctx->s[stream];
    for (unsigned i = 0; i < s->b[index].seq_size; ++i) {
        clear_channel_params(s->b[i].channel_params, channels);
        default_decoding_params(j->ctx, &s->b[i].decoding_params);
    }
    return true;
}

bool mlpe_analyze(uint64_t raw, uint64_t stream, uint64_t *status)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    *status = (uint64_t)(int64_t)analyze_sample_buffer(j->ctx, &j->ctx->s[stream]);
    return true;
}

bool mlpe_seal_major(uint64_t raw)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    MLPEncodeContext *c = j->ctx;
    c->major_frame_size = c->next_major_frame_size;
    c->next_major_frame_size = 0;
    c->major_number_of_frames = c->next_major_number_of_frames;
    c->next_major_number_of_frames = 0;
    return true;
}

bool mlpe_advance_frame(uint64_t raw)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    j->ctx->avctx->frame_num++;
    return true;
}

bool mlpe_publish(uint64_t raw, uint64_t bytes, uint64_t samples)
{
    MLPEFrame *j = (MLPEFrame *)(uintptr_t)raw;
    ff_af_queue_remove(&j->ctx->afq, FFMIN(samples, j->ctx->afq.remaining_samples),
                       &j->pkt->pts, &j->pkt->duration);
    av_shrink_packet(j->pkt, bytes);
    return true;
}

static int mlp_encode_frame(AVCodecContext *avctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    MLPEncodeContext *c = avctx->priv_data;
    MLPEFrame job = { c, pkt, frame };
    uint64_t status, produced;
    if (!vive_mlp_encode_lifecycle((uintptr_t)&job, !!frame, frame && frame->data[0],
            frame ? frame->nb_samples : 0, avctx->ch_layout.nb_channels, avctx->frame_size,
            avctx->frame_num, c->cur_restart_interval, c->min_restart_interval, c->restart_intervals,
            c->num_substreams, c->afq.remaining_samples, c->last_frames, &status, &produced))
        return AVERROR_EXTERNAL;
    *got = produced;
    return (int)(int64_t)status;
}
