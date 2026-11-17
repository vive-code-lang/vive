/* SPDX-License-Identifier: LGPL-2.1-or-later */
static CFDictionaryRef vt_cv_buffer_copy_attachments(CVBufferRef, CVAttachmentMode);
static CFStringRef vt_named_cf_color(unsigned kind, int code, unsigned name)
{
    switch (name) {
    case 1:
#if HAVE_KCVIMAGEBUFFERTRANSFERFUNCTION_ITU_R_2100_HLG
        if (__builtin_available(macOS 10.13, iOS 11, tvOS 11, watchOS 4, *)) {
            if (kind == 0) return CVYCbCrMatrixGetStringForIntegerCodePoint(code);
            if (kind == 1) return CVColorPrimariesGetStringForIntegerCodePoint(code);
            return CVTransferFunctionGetStringForIntegerCodePoint(code);
        }
#endif
        return NULL;
    case 2: return kCVImageBufferChromaLocation_Left;
    case 3: return kCVImageBufferChromaLocation_Center;
    case 4: return kCVImageBufferChromaLocation_TopLeft;
    case 5: return kCVImageBufferChromaLocation_Top;
    case 6: return kCVImageBufferChromaLocation_BottomLeft;
    case 7: return kCVImageBufferChromaLocation_Bottom;
    case 8: /* AVCOL_SPC_BT2020_NCL */
#if HAVE_KCVIMAGEBUFFERYCBCRMATRIX_ITU_R_2020
        if (__builtin_available(macOS 10.11, iOS 9, *))
            return kCVImageBufferYCbCrMatrix_ITU_R_2020;
#endif
        return CFSTR("ITU_R_2020");
    case 9: /* AVCOL_SPC_SMPTE170M */
        return kCVImageBufferYCbCrMatrix_ITU_R_601_4;
    case 10: /* AVCOL_SPC_BT709 */
        return kCVImageBufferYCbCrMatrix_ITU_R_709_2;
    case 11: /* AVCOL_SPC_SMPTE240M */
        return kCVImageBufferYCbCrMatrix_SMPTE_240M_1995;
    case 12: /* AVCOL_PRI_BT2020 */
#if HAVE_KCVIMAGEBUFFERCOLORPRIMARIES_ITU_R_2020
        if (__builtin_available(macOS 10.11, iOS 9, *))
            return kCVImageBufferColorPrimaries_ITU_R_2020;
#endif
        return CFSTR("ITU_R_2020");
    case 13: /* AVCOL_PRI_BT709 */
        return kCVImageBufferColorPrimaries_ITU_R_709_2;
    case 14: /* AVCOL_PRI_SMPTE170M */
        return kCVImageBufferColorPrimaries_SMPTE_C;
    case 15: /* AVCOL_PRI_BT470BG */
        return kCVImageBufferColorPrimaries_EBU_3213;
    case 16: /* AVCOL_TRC_SMPTE2084 */
#if HAVE_KCVIMAGEBUFFERTRANSFERFUNCTION_SMPTE_ST_2084_PQ
        if (__builtin_available(macOS 10.13, iOS 11, *))
            return kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ;
#endif
        return CFSTR("SMPTE_ST_2084_PQ");
    case 17: /* AVCOL_TRC_BT2020_12 */
#if HAVE_KCVIMAGEBUFFERTRANSFERFUNCTION_ITU_R_2020
        if (__builtin_available(macOS 10.11, iOS 9, *))
            return kCVImageBufferTransferFunction_ITU_R_2020;
#endif
        return CFSTR("ITU_R_2020");
    case 18: /* AVCOL_TRC_BT709 */
        return kCVImageBufferTransferFunction_ITU_R_709_2;
    case 19: /* AVCOL_TRC_SMPTE240M */
        return kCVImageBufferTransferFunction_SMPTE_240M_1995;
    case 20: /* AVCOL_TRC_SMPTE428 */
#if HAVE_KCVIMAGEBUFFERTRANSFERFUNCTION_SMPTE_ST_428_1
        if (__builtin_available(macOS 10.12, iOS 10, *))
            return kCVImageBufferTransferFunction_SMPTE_ST_428_1;
#endif
        return CFSTR("SMPTE_ST_428_1");
    case 21: /* AVCOL_TRC_ARIB_STD_B67 */
#if HAVE_KCVIMAGEBUFFERTRANSFERFUNCTION_ITU_R_2100_HLG
        if (__builtin_available(macOS 10.13, iOS 11, *))
            return kCVImageBufferTransferFunction_ITU_R_2100_HLG;
#endif
        return CFSTR("ITU_R_2100_HLG");
    case 22: /* AVCOL_TRC_GAMMA22 */
        return kCVImageBufferTransferFunction_UseGamma;
    default: return NULL;
    }
}

bool ff_vive_vtf_color(uint64_t kind, uint64_t code, uint64_t name, uint64_t *value)
{
    *value = (uintptr_t)vt_named_cf_color(kind, (int)code, name);
    return true;
}

static CFStringRef vt_color_cf(unsigned kind, int code)
{
    uint64_t result;
    return vive_vt_color_value(kind, code, &result) ? (CFStringRef)(uintptr_t)result : NULL;
}

CFStringRef av_map_videotoolbox_color_matrix_from_av(enum AVColorSpace code)
{
    return vt_color_cf(0, code);
}

CFStringRef av_map_videotoolbox_color_primaries_from_av(enum AVColorPrimaries code)
{
    return vt_color_cf(1, code);
}

CFStringRef av_map_videotoolbox_color_trc_from_av(enum AVColorTransferCharacteristic code)
{
    return vt_color_cf(2, code);
}

CFStringRef av_map_videotoolbox_chroma_loc_from_av(enum AVChromaLocation code)
{
    return vt_color_cf(3, code);
}
