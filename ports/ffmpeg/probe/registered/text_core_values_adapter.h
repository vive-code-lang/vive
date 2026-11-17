/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_TEXT_VALUES_ADAPTER_H
#define VIVE_FFPROBE_TEXT_VALUES_ADAPTER_H
#include "text_core_api.h"

bool ff_vive_value_native_trunc(uint64_t bits, uint64_t wide, uint64_t *result)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    *result = wide ? (int64_t)x : (int)x;
    return true;
}

bool ff_vive_value_log(uint64_t bits, uint64_t binary, uint64_t *result)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    x = binary ? log2(x) : log10(x);
    memcpy(result, &x, sizeof(x));
    return true;
}

bool ff_vive_value_float(uint64_t bits, uint64_t width, uint8_t *dst, size_t capacity, uint64_t *used)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    snprintf((char *)dst, capacity, "%0*.*f", (int)width, 6, x);
    *used = strlen((char *)dst);
    return true;
}

static inline void ff_vive_text_quantity(AVTextFormatContext *t, const char *key, uint64_t raw, const char *unit)
{
    uint8_t result[128];
    unsigned kind = unit == unit_second_str ? 1 : unit == unit_byte_str ? 2 : 0;
    const char *label = unit ? unit : "(null)";
    av_assert0(vive_ffprobe_value_quantity(result, sizeof(result), (const uint8_t *)label, strlen(label),
                                          raw, kind, t->opts.show_value_unit, t->opts.use_value_prefix,
                                          t->opts.use_byte_value_binary_prefix, t->opts.use_value_sexagesimal_format));
    avtext_print_string(t, key, (const char *)result, 0);
}

bool ff_vive_value_timebase(uint64_t ptr, uint64_t *num, uint64_t *den)
{
    const AVRational *q = (const AVRational *)(uintptr_t)ptr;
    *num = (int64_t)q->num; *den = (int64_t)q->den;
    return true;
}

bool ff_vive_value_absent(uint64_t out, uint64_t key)
{ avtext_print_string(ff_vive_text_context(out), (const char *)(uintptr_t)key, "N/A", AV_TEXTFORMAT_PRINT_STRING_OPTIONAL); return true; }

bool ff_vive_value_ticks(uint64_t out, uint64_t key, uint64_t value)
{ avtext_print_integer(ff_vive_text_context(out), (const char *)(uintptr_t)key, (int64_t)value, 0); return true; }

bool ff_vive_value_seconds(uint64_t out, uint64_t key, uint64_t raw)
{ ff_vive_text_quantity(ff_vive_text_context(out), (const char *)(uintptr_t)key, raw, unit_second_str); return true; }
#endif
