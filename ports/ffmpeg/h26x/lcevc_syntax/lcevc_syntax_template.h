/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef READ
#define LCSS_CURSOR .gb = rw
#define LCSS_WRITING 0
#else
#define LCSS_CURSOR .pb = rw
#define LCSS_WRITING 1
#endif

#define LCSS_BLOCK(symbol, type, call) \
    LCEVC_BLOCK_FUNC(symbol, (CodedBitstreamContext *ctx, RWContext *rw, type *cur, \
                              LCEVCProcessBlockState *state, int nut)) \
    { \
        LCSSJob j = { .ctx = ctx, LCSS_CURSOR, .current = cur, .state = state, .error = AVERROR_INVALIDDATA }; \
        uint64_t h = (uintptr_t)&j; \
        return call ? 0 : j.error; \
    }
LCSS_BLOCK(global_config, LCEVCRawGlobalConfig, vive_lcss_global(h, LCSS_WRITING))
LCSS_BLOCK(sequence_config, LCEVCRawSequenceConfig, vive_lcss_sequence(h, LCSS_WRITING))
LCSS_BLOCK(picture_config, LCEVCRawPictureConfig, vive_lcss_picture(h, LCSS_WRITING, nut))
LCSS_BLOCK(encoded_data, LCEVCRawEncodedData, vive_lcss_encoded(h, LCSS_WRITING))
LCSS_BLOCK(additional_info, LCEVCRawAdditionalInfo, vive_lcss_additional(h, LCSS_WRITING))
LCSS_BLOCK(filler, LCEVCRawFiller, vive_lcss_filler(h, LCSS_WRITING))

static int FUNC(nal)(CodedBitstreamContext *ctx, RWContext *rw, LCEVCRawNAL *cur, int nut)
{
    LCSSJob j = { .ctx = ctx, LCSS_CURSOR, .current = cur, .error = AVERROR_INVALIDDATA };
    return vive_lcss_nal((uintptr_t)&j, LCSS_WRITING, nut) ? 0 : j.error;
}
#undef LCSS_BLOCK
#undef LCSS_CURSOR
#undef LCSS_WRITING
