/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct { MLPEncodeContext *ctx; MLPSubstream *stream; } ViveMLPWriter;
static ViveMLPWriter *mlpe_writer(uint64_t job) { return (ViveMLPWriter *)(uintptr_t)job; }

bool mlpe_changed(uint64_t job, uint64_t index, uint64_t *result)
{
    *result = mlpe_writer(job)->stream->b[index].major_params_changed;
    return true;
}

bool mlpe_clear_check(uint64_t job)
{
    mlpe_writer(job)->stream->cur_restart_header->lossless_check_data = 0;
    return true;
}

bool mlpe_accumulate_check(uint64_t job)
{
    ViveMLPWriter *w = mlpe_writer(job);
    w->stream->restart_header.lossless_check_data ^= w->stream->b[w->ctx->frame_index].lossless_check_data;
    return true;
}

bool mlpe_restart(uint64_t job, uint8_t *dst, size_t size, uint64_t pos, uint64_t *next)
{
    ViveMLPWriter *w = mlpe_writer(job);
    RestartHeader *r = w->stream->cur_restart_header;
    const uint32_t values[] = { w->ctx->output_timing, r->min_channel, r->max_channel,
        r->max_matrix_channel, r->noise_shift, r->noisegen_seed, r->max_shift,
        r->max_huff_lsbs, r->max_output_bits, r->data_check_present, r->lossless_check_data };
    uint8_t fields[sizeof(values)];
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(values); ++i)
        AV_WL32(fields + i * 4, values[i]);
    return vive_mlp_write_restart(dst, size, fields, sizeof(fields), pos, next);
}

bool mlpe_parameters(uint64_t job, uint8_t *dst, size_t size, uint64_t pos,
                     uint64_t index, uint64_t change, uint64_t *next)
{
    ViveMLPWriter *w = mlpe_writer(job);
    const MLPBlock *block = &w->stream->b[index];
    const DecodingParams *dp = &block->major_decoding_params;
    const RestartHeader *r = w->stream->cur_restart_header;
    MLPECoding fields;
    mlpe_coding(&fields, dp, block->major_channel_params, r);
    return vive_mlp_write_parameters(dst, size, fields.matrices, sizeof(fields.matrices),
        fields.matrix_coeff, sizeof(fields.matrix_coeff), fields.shifts, sizeof(fields.shifts),
        fields.channels, sizeof(fields.channels),
        pos, dp->param_presence_flags, change, dp->blocksize, r->min_channel, r->max_channel,
        r->max_matrix_channel, dp->matrix_params.count, w->ctx->noise_type, HAVE_BIGENDIAN, next);
}

bool mlpe_residuals(uint64_t job, uint8_t *dst, size_t size, uint64_t pos, uint64_t index, uint64_t *next)
{
    ViveMLPWriter *w = mlpe_writer(job);
    *next = write_block_data_bits(w->ctx, w->stream, dst, size, pos, index);
    return true;
}

static uint8_t *write_substr(MLPEncodeContext *ctx, MLPSubstream *s, uint8_t *dst, int size,
                             int restart, uint16_t *length)
{
    ViveMLPWriter writer = { ctx, s };
    uint64_t used;
    s->cur_restart_header = &s->restart_header;
    unsigned count = s->major_filter_state_subblock + 1;
    av_assert0(vive_mlp_write_substream((uintptr_t)&writer, dst, size, s->major_cur_subblock_index, count,
        restart, ctx->last_frames, ctx->shorten_by, ctx->avctx->codec_id == AV_CODEC_ID_TRUEHD, &used));
    s->major_cur_subblock_index += count;
    s->major_filter_state_subblock = 0;
    *length = used;
    return dst + used;
}
