/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int FUNC(obu_header)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawOBUHeader *current)
{
    HEADER("OBU header");
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_obu_header)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(trailing_bits)(CodedBitstreamContext *ctx, RWContext *rw, int nb_bits)
{
    av_assert0(nb_bits > 0);
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, NULL);
    return VIVE_CBS_ROOT(av1_syntax_trailing_bits)((uintptr_t)&job, nb_bits) ? 0 : job.error;
}

static int FUNC(byte_alignment)(CodedBitstreamContext *ctx, RWContext *rw)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, NULL);
    return VIVE_CBS_ROOT(av1_syntax_byte_alignment)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(color_config)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawColorConfig *current, int seq_profile)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_color_config)((uintptr_t)&job, seq_profile) ? 0 : job.error;
}

static int FUNC(timing_info)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawTimingInfo *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_timing_info)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(decoder_model_info)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawDecoderModelInfo *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_decoder_model_info)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(sequence_header_obu)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawSequenceHeader *current)
{
    HEADER("Sequence Header");
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_sequence_header_obu)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(temporal_delimiter_obu)(CodedBitstreamContext *ctx, RWContext *rw)
{
    HEADER("Temporal Delimiter");
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, NULL);
    return VIVE_CBS_ROOT(av1_syntax_temporal_delimiter_obu)((uintptr_t)&job) ? 0 : job.error;
}
