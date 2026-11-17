/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int FUNC(quantization_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_quantization_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(delta_q_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_delta_q_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(delta_lf_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_delta_lf_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(cdef_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_cdef_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(lr_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_lr_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(read_tx_mode)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_read_tx_mode)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(frame_reference_mode)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_frame_reference_mode)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(global_motion_param)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current, int type, int ref, int idx)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_global_motion_param)((uintptr_t)&job, type, ref, idx) ? 0 : job.error;
}

static int FUNC(global_motion_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_global_motion_params)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(film_grain_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFilmGrainParams *current, AV1RawFrameHeader *frame_header)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    job.aux = frame_header;
    return VIVE_CBS_ROOT(av1_syntax_film_grain_params)((uintptr_t)&job) ? 0 : job.error;
}
