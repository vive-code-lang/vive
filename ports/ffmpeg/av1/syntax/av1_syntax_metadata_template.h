/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included once per CBS read/write instantiation. */
#define AV1_META_JOB AV1SyntaxJob job = AV1_SYNTAX_JOB(rw, current)
#define AV1_META_PTR ((uintptr_t)&job)
#define AV1_META_ERROR (job.error ? job.error : AVERROR_BUG)
#define AV1_META_APPLY(root, ...) \
    (VIVE_CBS_ROOT(root)(__VA_ARGS__) ? 0 : AV1_META_ERROR)

#if CBS_AV1_OBU_TILE_LIST
static int FUNC(tile_list_obu)(CodedBitstreamContext *ctx, RWContext *rw,
                               AV1RawTileList *current)
{
    AV1_META_JOB;
    return AV1_META_APPLY(av1_syntax_tile_list, AV1_META_PTR);
}
#endif

#if CBS_AV1_OBU_METADATA
#define AV1_META_BODY(name, type, title, root, ...) \
static int FUNC(name)(CodedBitstreamContext *ctx, RWContext *rw, type *current) \
{ \
    AV1_META_JOB; \
    HEADER(title); \
    return AV1_META_APPLY(root, __VA_ARGS__); \
}
AV1_META_BODY(metadata_hdr_cll, AV1RawMetadataHDRCLL, "HDR CLL Metadata", av1_syntax_hdr_cll, AV1_META_PTR)
AV1_META_BODY(metadata_hdr_mdcv, AV1RawMetadataHDRMDCV, "HDR MDCV Metadata", av1_syntax_hdr_mdcv, AV1_META_PTR)
AV1_META_BODY(metadata_itut_t35, AV1RawMetadataITUTT35, "ITU-T T.35 Metadata", av1_syntax_t35, AV1_META_PTR)
AV1_META_BODY(metadata_timecode, AV1RawMetadataTimecode, "Timecode Metadata", av1_syntax_timecode, AV1_META_PTR)
AV1_META_BODY(metadata_unknown, AV1RawMetadataUnknown, "Unknown Metadata", av1_syntax_byte_payload, AV1_META_PTR, 1090)
#undef AV1_META_BODY

static int FUNC(scalability_structure)(CodedBitstreamContext *ctx, RWContext *rw,
                                       AV1RawMetadataScalability *current)
{
    AV1_META_JOB;
    return AV1_META_APPLY(av1_syntax_scalability_structure, AV1_META_PTR);
}

static int FUNC(metadata_scalability)(CodedBitstreamContext *ctx, RWContext *rw,
                                      AV1RawMetadataScalability *current)
{
    AV1_META_JOB;
    uint64_t has_structure;
    HEADER("Scalability Metadata");
    int err = AV1_META_APPLY(av1_syntax_scalability, AV1_META_PTR, &has_structure);
    if (err < 0)
        return err;
    return has_structure ? FUNC(scalability_structure)(ctx, rw, current) : 0;
}

static int FUNC(metadata_obu)(CodedBitstreamContext *ctx, RWContext *rw,
                              AV1RawMetadata *current)
{
    AV1_META_JOB;
    uint64_t kind;
    int err = AV1_META_APPLY(av1_syntax_metadata_kind, AV1_META_PTR, &kind);
    if (err < 0)
        return err;
    switch (kind) {
    case AV1_METADATA_TYPE_HDR_CLL:
        return FUNC(metadata_hdr_cll)(ctx, rw, &current->metadata.hdr_cll);
    case AV1_METADATA_TYPE_HDR_MDCV:
        return FUNC(metadata_hdr_mdcv)(ctx, rw, &current->metadata.hdr_mdcv);
    case AV1_METADATA_TYPE_SCALABILITY:
        return FUNC(metadata_scalability)(ctx, rw, &current->metadata.scalability);
    case AV1_METADATA_TYPE_ITUT_T35:
        return FUNC(metadata_itut_t35)(ctx, rw, &current->metadata.itut_t35);
    case AV1_METADATA_TYPE_TIMECODE:
        return FUNC(metadata_timecode)(ctx, rw, &current->metadata.timecode);
    default:
        return FUNC(metadata_unknown)(ctx, rw, &current->metadata.unknown);
    }
}
#endif

#if CBS_AV1_OBU_PADDING
static int FUNC(padding_obu)(CodedBitstreamContext *ctx, RWContext *rw,
                             AV1RawPadding *current)
{
    AV1_META_JOB;
    HEADER("Padding");
    return AV1_META_APPLY(av1_syntax_byte_payload, AV1_META_PTR, 1091);
}
#endif
#undef AV1_META_APPLY
#undef AV1_META_ERROR
#undef AV1_META_PTR
#undef AV1_META_JOB
