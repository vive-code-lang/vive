/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* All selected children are the direction's existing typed CBS entry points. */
static int FUNC(uncompressed_header)(CodedBitstreamContext *, RWContext *, AV1RawFrameHeader *);

static int FUNC(vive_frame_child)(AV1SyntaxJob *job, unsigned child)
{
    CodedBitstreamContext *ctx = job->ctx;
    AV1RawFrameHeader *current = job->record;
#ifdef READ
    RWContext *rw = job->gb;
#else
    RWContext *rw = job->pb;
#endif
    switch (child) {
#define AV1_CHILD(id, name) case id: return FUNC(name)(ctx, rw, current)
        AV1_CHILD(0, frame_size);
        AV1_CHILD(1, render_size);
        AV1_CHILD(2, set_frame_refs);
        AV1_CHILD(3, frame_size_with_refs);
        AV1_CHILD(4, interpolation_filter);
        AV1_CHILD(5, tile_info);
        AV1_CHILD(6, quantization_params);
        AV1_CHILD(7, segmentation_params);
        AV1_CHILD(8, delta_q_params);
        AV1_CHILD(9, delta_lf_params);
        AV1_CHILD(10, loop_filter_params);
        AV1_CHILD(11, cdef_params);
        AV1_CHILD(12, lr_params);
        AV1_CHILD(13, read_tx_mode);
        AV1_CHILD(14, frame_reference_mode);
        AV1_CHILD(15, skip_mode_params);
        AV1_CHILD(16, global_motion_params);
    case 17: return FUNC(film_grain_params)(ctx, rw, &current->film_grain, current);
        AV1_CHILD(18, uncompressed_header);
    case 19: {
        CodedBitstreamAV1Context *priv = ctx->priv_data;
        av_assert0(priv->frame_header_ref && priv->frame_header);
        size_t bits = priv->frame_header_size;
        return VIVE_CBS_ROOT(av1_syntax_frame_copy)((uintptr_t)job, priv->frame_header,
                                                    (bits + 7) / 8, bits) ? 0 : job->error;
    }
    case 20: return FUNC(byte_alignment)(ctx, rw);
#undef AV1_CHILD
    }
    return AVERROR_BUG;
}

static AV1FrameMethods FUNC(vive_frame_methods) = { FUNC(vive_frame_child) };

static int FUNC(uncompressed_header)(CodedBitstreamContext *ctx, RWContext *rw,
                                     AV1RawFrameHeader *current)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    job.aux = &FUNC(vive_frame_methods);
    return VIVE_CBS_ROOT(av1_syntax_uncompressed)((uintptr_t)&job) ? 0 : job.error;
}

static int FUNC(frame_header_obu)(CodedBitstreamContext *ctx, RWContext *rw,
                                  AV1RawFrameHeader *current, int redundant,
                                  AVBufferRef *rw_buffer_ref)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    job.aux = &FUNC(vive_frame_methods);
    job.buffer = rw_buffer_ref;
    return VIVE_CBS_ROOT(av1_syntax_frame_header)((uintptr_t)&job, redundant) ? 0 : job.error;
}
