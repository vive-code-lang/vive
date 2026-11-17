/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in each CBS read/write instantiation. */

static int FUNC(tile_group_obu)(CodedBitstreamContext *ctx, RWContext *rw, AV1RawTileGroup *current)
{
    HEADER("Tile Group");
    AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current);
    uint64_t last;
    if (!VIVE_CBS_ROOT(av1_syntax_tile_group)((uintptr_t)&job, &last))
        return job.error ? job.error : AVERROR_BUG;
    int err = FUNC(byte_alignment)(ctx, rw);
    if (err >= 0 && last)
        ((CodedBitstreamAV1Context *)ctx->priv_data)->seen_frame_header = 0;
    return err;
}
