/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct { MLPEncodeContext *c; MLPSubstream *s; int error; } MLPEAnalysis;
static MLPEAnalysis *mlpe_analysis(uint64_t job) { return (MLPEAnalysis *)(uintptr_t)job; }

bool mlpe_block_shape(uint64_t job, uint64_t block, uint64_t size)
{
    mlpe_analysis(job)->s->b[block].decoding_params.blocksize = size;
    return true;
}

bool mlpe_copy_input(uint64_t job, uint64_t src, uint64_t dst, uint64_t offset, uint64_t count, uint64_t last)
{
    MLPSubstream *s = mlpe_analysis(job)->s;
    for (unsigned ch = 0; ch <= last; ++ch)
        memcpy(s->b[dst].decoding_params.sample_buffer[ch], s->b[src].inout_buffer[ch] + offset,
               count * sizeof(int32_t));
    return true;
}

#define MLPE_ANALYSIS_CALLBACK(name, target)                   \
    bool name(uint64_t job)                                    \
    {                                                          \
        MLPEAnalysis *a = mlpe_analysis(job);                   \
        target(a->c, a->s);                                    \
        return true;                                           \
    }
MLPE_ANALYSIS_CALLBACK(mlpe_find_shifts, determine_output_shift)
MLPE_ANALYSIS_CALLBACK(mlpe_noise_planes, generate_2_noise_channels)
MLPE_ANALYSIS_CALLBACK(mlpe_fit_matrix, lossless_matrix_coeffs)
MLPE_ANALYSIS_CALLBACK(mlpe_rematrix, rematrix_channels)
MLPE_ANALYSIS_CALLBACK(mlpe_quantize, determine_quant_step_size)
MLPE_ANALYSIS_CALLBACK(mlpe_score_offsets, determine_bits)
MLPE_ANALYSIS_CALLBACK(mlpe_select_books, set_best_codebook)
#undef MLPE_ANALYSIS_CALLBACK

bool mlpe_filter_limit(uint64_t job, uint64_t ch, uint64_t *limit)
{
    *limit = mlpe_analysis(job)->s->b[1].decoding_params.max_order[ch];
    return true;
}

bool mlpe_store_limit(uint64_t job, uint64_t ch, uint64_t limit)
{
    mlpe_analysis(job)->s->b[1].decoding_params.max_order[ch] = limit;
    return true;
}

bool mlpe_collect_pcm(uint64_t job, uint64_t ch, uint64_t index, uint64_t offset, uint64_t *n)
{
    MLPEAnalysis *a = mlpe_analysis(job);
    const DecodingParams *dp = &a->s->b[index].decoding_params;
    memcpy(a->c->lpc_sample_buffer + offset, dp->sample_buffer[ch], dp->blocksize * sizeof(int32_t));
    *n = dp->blocksize;
    return true;
}

bool mlpe_fit_lpc(uint64_t job, uint64_t ch, uint64_t count, uint64_t limit,
                  uint64_t *order, uint64_t *shift)
{
    MLPEAnalysis *a = mlpe_analysis(job);
    MLPEncodeContext *c = a->c;
    LPCContext *l = &c->lpc_ctx;
    int shifts[MAX_LPC_ORDER];
    if (l->blocksize != count || l->max_order != limit || l->lpc_type != c->lpc_type) {
        ff_lpc_end(l);
        a->error = ff_lpc_init(l, count, limit, c->lpc_type);
        if (a->error < 0)
            return false;
        c->vive_arithmetic = vive_lpc_arithmetic(limit);
    }
    return vive_mlp_fit_model((const uint8_t *)c->lpc_sample_buffer, count * sizeof(int32_t),
        (uint8_t *)a->s->coefs[ch], limit * sizeof(a->s->coefs[ch][0]), (uint8_t *)shifts, sizeof(shifts),
        (uint8_t *)l->lls_models, sizeof(l->lls_models), (uint8_t *)l->windowed_samples, count * sizeof(double),
        (uint8_t *)a->s->b[1].channel_params[ch].coeff[FIR], MAX_FIR_ORDER * sizeof(int32_t),
        count, limit, c->lpc_coeff_precision, c->lpc_type, c->lpc_passes, c->prediction_order,
        HAVE_BIGENDIAN, c->vive_arithmetic, order, shift);
}

bool mlpe_set_filter(uint64_t job, uint64_t ch, uint64_t order, uint64_t shift)
{
    MLPEAnalysis *a = mlpe_analysis(job);
    ChannelParams *cp = &a->s->b[1].channel_params[ch];
    FilterParams *fp = &cp->filter_params[FIR];
    fp->order = order;
    fp->shift = shift;
    code_filter_coeffs(a->c, fp, cp->coeff[FIR]);
    return true;
}

bool mlpe_disable_filter(uint64_t job, uint64_t ch)
{
    mlpe_analysis(job)->s->b[1].channel_params[ch].filter_params[FIR].order = 0;
    return true;
}

bool mlpe_predict(uint64_t job, uint64_t ch, uint64_t *accepted)
{
    MLPEAnalysis *a = mlpe_analysis(job);
    *accepted = apply_filter(a->c, a->s, ch) == 0;
    return true;
}

bool mlpe_copy_matrix(uint64_t job, uint64_t index)
{
    MLPSubstream *s = mlpe_analysis(job)->s;
    const MatrixParams *src = &s->b[1].decoding_params.matrix_params;
    MatrixParams *dst = &s->b[index].decoding_params.matrix_params;
    dst->count = src->count;
    if (src->count) {
        memcpy(dst->outch, src->outch, sizeof(dst->outch));
        memcpy(dst->fbits, src->fbits, sizeof(dst->fbits));
        memcpy(dst->noise_shift, src->noise_shift, sizeof(dst->noise_shift));
        memcpy(dst->lsb_bypass, src->lsb_bypass, sizeof(dst->lsb_bypass));
        memcpy(dst->coeff, src->coeff, sizeof(dst->coeff));
    }
    return true;
}

bool mlpe_copy_shifts(uint64_t job, uint64_t index, uint64_t matrices, uint64_t channels)
{
    MLPSubstream *s = mlpe_analysis(job)->s;
    const DecodingParams *src = &s->b[1].decoding_params;
    DecodingParams *dst = &s->b[index].decoding_params;
    memcpy(dst->output_shift, src->output_shift, matrices + 1);
    memcpy(dst->quant_step_size, src->quant_step_size, channels + 1);
    return true;
}

bool mlpe_copy_filters(uint64_t job, uint64_t index, uint64_t last)
{
    MLPSubstream *s = mlpe_analysis(job)->s;
    for (unsigned ch = 0; ch <= last; ++ch) {
        const ChannelParams *src = &s->b[1].channel_params[ch];
        ChannelParams *dst = &s->b[index].channel_params[ch];
        for (unsigned f = 0; f < NUM_FILTERS; ++f) {
            unsigned order = src->filter_params[f].order;
            dst->filter_params[f].order = order;
            if (order) {
                dst->filter_params[f] = src->filter_params[f];
                memcpy(dst->coeff[f], src->coeff[f], order * sizeof(int32_t));
            }
        }
    }
    return true;
}

bool mlpe_snapshot(uint64_t job, uint64_t index, uint64_t first, uint64_t last,
                   uint64_t matrices, uint64_t *shift, uint64_t *lsbs)
{
    MLPBlock *b = &mlpe_analysis(job)->s->b[index];
    uint8_t widths[MAX_CHANNELS * 2] = { 0 };
    b->major_decoding_params = b->decoding_params;
    for (unsigned ch = 0; ch <= matrices; ++ch)
        widths[2 * ch] = b->decoding_params.output_shift[ch];
    for (unsigned ch = first; ch <= last; ++ch) {
        widths[2 * ch + 1] = b->channel_params[ch].huff_lsbs;
        b->major_channel_params[ch] = b->channel_params[ch];
    }
    return vive_mlp_header_widths(widths, sizeof(widths), first, last, matrices, shift, lsbs);
}

bool mlpe_width(uint64_t job, uint64_t index, uint64_t *bits)
{
    *bits = mlpe_analysis(job)->s->b[index].max_output_bits;
    return true;
}

bool mlpe_mark_changed(uint64_t job, uint64_t index)
{
    MLPEAnalysis *a = mlpe_analysis(job);
    a->s->b[index].major_params_changed = compare_decoding_params(a->c, a->s, index);
    return true;
}

static void set_major_params(MLPEncodeContext *c, MLPSubstream *s)
{
    MLPEAnalysis a = { c, s, 0 };
    RestartHeader *r = s->cur_restart_header = &s->restart_header;
    uint64_t shift, lsbs, bits;
    av_assert0(vive_mlp_major_snapshot((uintptr_t)&a, s->b[c->restart_intervals - 1].seq_size,
        c->number_of_frames, c->cur_restart_interval, r->min_channel, r->max_channel, r->max_matrix_channel,
        &shift, &lsbs, &bits));
    r->max_shift = shift;
    r->max_huff_lsbs = lsbs;
    r->max_output_bits = bits;
    s->major_filter_state_subblock = 1;
    s->major_cur_subblock_index = 0;
}

static int analyze_sample_buffer(MLPEncodeContext *c, MLPSubstream *s)
{
    MLPEAnalysis a = { c, s, 0 };
    const RestartHeader *r = s->cur_restart_header = &s->restart_header;
    if (!vive_mlp_analyze_interval((uintptr_t)&a, c->number_of_frames,
        c->cur_restart_interval, c->frame_index, c->avctx->frame_size,
        r->min_channel, r->max_channel, r->max_matrix_channel))
        return a.error ? a.error : AVERROR_EXTERNAL;
    return 0;
}

static int process_major_frame(MLPEncodeContext *c, MLPSubstream *s)
{
    MLPEAnalysis a = { c, s, 0 };
    const RestartHeader *r = s->cur_restart_header = &s->restart_header;
    c->number_of_frames = c->major_number_of_frames;
    if (!vive_mlp_replay_interval((uintptr_t)&a, c->cur_restart_interval, r->min_channel, r->max_channel))
        return a.error ? a.error : AVERROR_EXTERNAL;
    return 0;
}
