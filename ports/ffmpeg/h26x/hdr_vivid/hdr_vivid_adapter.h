/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_bit_context.h>
#include <vive_hdr_vivid.h>

/* Absolute field offsets for the first window/tone/spline. The final
 * entries describe the native array strides and AVRational members. */
#define HDR_VIVID_WORD(v) ((v) >> 24) & 255, ((v) >> 16) & 255, ((v) >> 8) & 255, (v) & 255
#define HDR_VIVID_FIELD(f) HDR_VIVID_WORD(offsetof(AVDynamicHDRVivid, f))
#define HDR_VIVID_WINDOW(f) HDR_VIVID_FIELD(params[0].f)
#define HDR_VIVID_TONE(f) HDR_VIVID_WINDOW(tm_params[0].f)
#define HDR_VIVID_SPLINE(f) HDR_VIVID_TONE(three_spline[0].f)
static const uint8_t vivid_fields[] = {
    HDR_VIVID_FIELD(system_start_code), HDR_VIVID_FIELD(num_windows),
    HDR_VIVID_WINDOW(minimum_maxrgb), HDR_VIVID_WINDOW(average_maxrgb),
    HDR_VIVID_WINDOW(variance_maxrgb), HDR_VIVID_WINDOW(maximum_maxrgb),
    HDR_VIVID_WINDOW(tone_mapping_mode_flag), HDR_VIVID_WINDOW(tone_mapping_param_num),
    HDR_VIVID_TONE(targeted_system_display_maximum_luminance), HDR_VIVID_TONE(base_enable_flag),
    HDR_VIVID_TONE(base_param_m_p), HDR_VIVID_TONE(base_param_m_m), HDR_VIVID_TONE(base_param_m_a),
    HDR_VIVID_TONE(base_param_m_b), HDR_VIVID_TONE(base_param_m_n),
    HDR_VIVID_TONE(base_param_k1), HDR_VIVID_TONE(base_param_k2), HDR_VIVID_TONE(base_param_k3),
    HDR_VIVID_TONE(base_param_Delta_enable_mode), HDR_VIVID_TONE(base_param_Delta),
    HDR_VIVID_TONE(three_Spline_enable_flag), HDR_VIVID_TONE(three_Spline_num),
    HDR_VIVID_SPLINE(th_mode), HDR_VIVID_SPLINE(th_enable_mb), HDR_VIVID_SPLINE(th_enable),
    HDR_VIVID_SPLINE(th_delta1), HDR_VIVID_SPLINE(th_delta2), HDR_VIVID_SPLINE(enable_strength),
    HDR_VIVID_WINDOW(color_saturation_mapping_flag), HDR_VIVID_WINDOW(color_saturation_num),
    HDR_VIVID_WINDOW(color_saturation_gain[0]),
    HDR_VIVID_WORD(sizeof(AVHDRVividColorToneMappingParams)), HDR_VIVID_WORD(sizeof(AVHDRVivid3SplineParams)),
    HDR_VIVID_WORD(sizeof(AVRational)), HDR_VIVID_WORD(offsetof(AVRational, den)),
    HDR_VIVID_WORD(FF_ARRAY_ELEMS(((AVHDRVividColorToneMappingParams *)0)->three_spline))
};
#undef HDR_VIVID_SPLINE
#undef HDR_VIVID_TONE
#undef HDR_VIVID_WINDOW
#undef HDR_VIVID_FIELD
#undef HDR_VIVID_WORD

int ff_parse_itu_t_t35_to_dynamic_hdr_vivid(AVDynamicHDRVivid *metadata, const uint8_t *data, int size)
{
    GetBitContext reader;
    if (!metadata)
        return AVERROR(ENOMEM);
    int ret = init_get_bits8(&reader, data, size);
    if (ret < 0)
        return ret;
    FFViveH26xBits bits = ff_vive_h26x_bits(&reader);
    return vive_hdr_vivid_t35(bits.data, bits.bytes, (uint8_t *)metadata, sizeof(*metadata),
                              vivid_fields, sizeof(vivid_fields), bits.end, bits.limit, HAVE_BIGENDIAN)
           ? 0 : AVERROR_INVALIDDATA;
}
