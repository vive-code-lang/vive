/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in each CBS read/write instantiation. */

static int FUNC(segmentation_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_segmentation)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(loop_filter_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_loop_filter)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(skip_mode_params)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_skip_mode)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}
