/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_LINE_FORMATS_ADAPTER_H
#define VIVE_FFPROBE_LINE_FORMATS_ADAPTER_H
#include <line_formats_api.h>
#include "libavutil/avassert.h"

enum FFViveLineWriter { FF_VIVE_DEFAULT = 0, FF_VIVE_COMPACT = 2, FF_VIVE_FLAT = 3, FF_VIVE_INI = 4 };

static inline int ff_vive_line_init(AVTextFormatContext *out, int flat, const char *separator,
                                    const char *mode, char *active_separator, int *active_escape)
{
    uint64_t byte, escape, error;
    av_assert0(vive_ffprobe_line_options((const uint8_t *)separator, strlen(separator),
                                        (const uint8_t *)mode, strlen(mode), flat, &byte, &escape, &error));
    if (error == 1) {
        av_log(out, AV_LOG_ERROR, "Item separator '%s' specified, but must contain a single character\n", separator);
        return AVERROR(EINVAL);
    }
    if (error == 2) {
        av_log(out, AV_LOG_ERROR, "Unknown escape mode '%s'\n", mode);
        return AVERROR(EINVAL);
    }
    *active_separator = (char)byte;
    if (active_escape) *active_escape = escape;
    return 0;
}

static inline void ff_vive_line_section(AVTextFormatContext *out, const void *data, enum FFViveLineWriter writer,
                                        int opening, int *nested, int wrappers, int print_section, int hierarchical, char sep)
{
    const AVTextFormatSection *s = tf_get_section(out, out->level);
    const AVTextFormatSection *p = tf_get_parent_section(out, out->level);
    const char *element, *kind = "", *parent = "";
    unsigned previous = 0, type_index = 0;
    uint8_t tmp[512];
    uint64_t next_nested, next_count;
    if (!s) return;
    element = s->element_name ? s->element_name : s->name;
    if (p) {
        previous = out->nb_item[out->level-1];
        parent = out->section_pbuf[out->level-1].str;
        if (p->flags & AV_TEXTFORMAT_SECTION_FLAG_NUMBERING_BY_TYPE)
            type_index = out->nb_item_type[out->level-1][s->id];
        if (writer == FF_VIVE_COMPACT && opening && (s->flags & AV_TEXTFORMAT_SECTION_FLAG_HAS_TYPE))
            kind = av_x_if_null(s->get_type(data), "");
    }
    av_assert0(vive_ffprobe_line_section((uintptr_t)out, tmp, sizeof(tmp), (uintptr_t)&out->section_pbuf[out->level],
                                        (const uint8_t *)s->name, strlen(s->name),
                                        (const uint8_t *)element, strlen(element), (const uint8_t *)kind, strlen(kind),
                                        (const uint8_t *)parent, strlen(parent), writer, opening, p != NULL,
                                        s->flags, p ? p->flags : 0, previous, type_index, out->nb_item[out->level],
                                        nested ? nested[out->level] : 0, wrappers, print_section, (unsigned char)sep,
                                        hierarchical, &next_nested, &next_count));
    if (nested) nested[out->level] = next_nested;
    out->nb_item[out->level] = next_count;
}

static inline void ff_vive_line_field(AVTextFormatContext *out, enum FFViveLineWriter writer, const char *key,
                                      const char *text, int64_t number, int integer, int nokey, int escape, char sep)
{
    const char *prefix = out->section_pbuf[out->level].str;
    uint8_t tmp[512];
    av_assert0(vive_ffprobe_line_field((uintptr_t)out, tmp, sizeof(tmp), (const uint8_t *)prefix, strlen(prefix),
                                       (const uint8_t *)key, strlen(key), (const uint8_t *)text, strlen(text),
                                       writer, integer, number, out->nb_item[out->level], nokey, escape, (unsigned char)sep));
}
#endif
