/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in each CBS read/write instantiation. */

static int FUNC(set_frame_refs)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_set_frame_refs)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(superres_params)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_superres)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(frame_size)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_frame_size)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(render_size)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_render_size)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(frame_size_with_refs)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_frame_size_with_refs)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(interpolation_filter)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_interpolation)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}

static int FUNC(tile_info)(CodedBitstreamContext *ctx, RWContext *rw,
                        AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    return VIVE_CBS_ROOT(av1_syntax_tile_info)((uintptr_t)&job) ? 0 :
           (job.error ? job.error : AVERROR_BUG);
}
