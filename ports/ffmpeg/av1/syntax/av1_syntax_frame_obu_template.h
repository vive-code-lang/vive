/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int FUNC(frame_obu)(CodedBitstreamContext *ctx, RWContext *rw,
                           AV1RawFrame *current, AVBufferRef *rw_buffer_ref)
{
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, &current->header);
    job.aux = &FUNC(vive_frame_methods);
    job.buffer = rw_buffer_ref;
    return VIVE_CBS_ROOT(av1_syntax_frame_obu)((uintptr_t)&job) ? 0 : job.error;
}
