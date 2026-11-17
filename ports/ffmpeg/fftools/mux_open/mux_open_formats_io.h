/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

#include "mux_open_accessors.h"

VIVE_MUX_APPLY(vmo_pixfmt_get_pix_fmt, ViveMuxPixFmtParse, (s->fmt = av_get_pix_fmt(s->name)))

VIVE_MUX_READ(vmo_pixfmt_read_fmt, ViveMuxPixFmtParse, (uint64_t)(s->fmt))

VIVE_MUX_APPLY(vmo_pixfmt_log_unknown_pixel_format_requested, ViveMuxPixFmtParse, (av_log(s->ost, AV_LOG_FATAL, "Unknown pixel format requested: %s.\n", s->name)))

bool vmo_pixfmt_query_supported_formats(uint64_t state)
{
    ViveMuxPixFmtParse *s = (ViveMuxPixFmtParse *)(uintptr_t)state;
    s->ret = avcodec_get_supported_config(s->ost->enc->enc_ctx, NULL, AV_CODEC_CONFIG_PIX_FORMAT,
                                           0, (const void **) &s->fmts, NULL);
    return true;
}

VIVE_MUX_READ(vmo_pixfmt_read_ret, ViveMuxPixFmtParse, (uint64_t)(s->ret))

VIVE_MUX_READ(vmo_pixfmt_has_fmts, ViveMuxPixFmtParse, !!(s->fmts))

VIVE_MUX_READ(vmo_pixfmt_pixfmt_in_list, ViveMuxPixFmtParse, !!(pixfmt_in_list(s->fmts, s->fmt)))

bool vmo_pixfmt_get_pix_fmt_name(uint64_t state)
{
    ViveMuxPixFmtParse *s = (ViveMuxPixFmtParse *)(uintptr_t)state;
    s->name_canonical = av_get_pix_fmt_name(s->fmt);
    s->len = strlen(s->name_canonical);
    return true;
}

VIVE_MUX_READ(vmo_pixfmt_strcmp, ViveMuxPixFmtParse, !!(strcmp(s->name, s->name_canonical)))

VIVE_MUX_READ(vmo_pixfmt_strcmp_le, ViveMuxPixFmtParse, !!(strcmp(s->name_canonical + s->len - 2, "le")))

VIVE_MUX_READ(vmo_pixfmt_strcmp_be, ViveMuxPixFmtParse, !!(strcmp(s->name_canonical + s->len - 2, "be")))

bool vmo_pixfmt_snprintf(uint64_t state)
{
    ViveMuxPixFmtParse *s = (ViveMuxPixFmtParse *)(uintptr_t)state;
    snprintf(s->name_other, sizeof(s->name_other), "%s%ce",
                         s->name, s->name_canonical[s->len - 2] == 'l' ? 'b' : 'l');
    s->fmt_other = av_get_pix_fmt(s->name_other);
    return true;
}

VIVE_MUX_READ(vmo_pixfmt_read_fmt_other, ViveMuxPixFmtParse, (uint64_t)(s->fmt_other))

VIVE_MUX_READ(vmo_pixfmt_pixfmt_in_list_2, ViveMuxPixFmtParse, !!(pixfmt_in_list(s->fmts, s->fmt_other)))

bool vmo_pixfmt_log_mapping_pixel_format(uint64_t state)
{
    ViveMuxPixFmtParse *s = (ViveMuxPixFmtParse *)(uintptr_t)state;
    av_log(s->ost, AV_LOG_VERBOSE, "Mapping pixel format %s->%s\n",
                           s->name, s->name_other);
    s->fmt = s->fmt_other;
    return true;
}

VIVE_MUX_APPLY(vmo_pixfmt_choose_pixel_fmt, ViveMuxPixFmtParse, (s->fmt = choose_pixel_fmt(s->ost->enc->enc_ctx, s->fmt)))
