/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_OUTPUT_ADAPTER_H
#define VIVE_FFPROBE_OUTPUT_ADAPTER_H
#include "output_api.h"

static inline AVTextFormatContext *ff_vive_field_context(uint64_t out)
{ return (AVTextFormatContext *)(uintptr_t)out; }

bool ff_vive_field_integer(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value)
{
    avtext_print_integer(ff_vive_field_context(out), (const char *)key, (int64_t)value, 0);
    return true;
}

bool ff_vive_field_ts(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value, uint64_t duration)
{
    avtext_print_ts(ff_vive_field_context(out), (const char *)key, (int64_t)value, duration);
    return true;
}

bool ff_vive_field_time(uint64_t out, const uint8_t *key, size_t key_size,
                        uint64_t value, uint64_t num, uint64_t den, uint64_t duration)
{
    const AVRational base = { (int)num, (int)den };
    avtext_print_time(ff_vive_field_context(out), (const char *)key, (int64_t)value, &base, duration);
    return true;
}

bool ff_vive_field_ratio(uint64_t out, const uint8_t *key, size_t key_size, uint64_t num, uint64_t den, uint64_t sep)
{
    avtext_print_rational(ff_vive_field_context(out), (const char *)key, (AVRational){ (int)num, (int)den }, (char)sep);
    return true;
}

bool ff_vive_field_text(uint64_t out, const uint8_t *key, size_t key_size, const uint8_t *text, size_t size, uint64_t optional)
{
    avtext_print_string(ff_vive_field_context(out), (const char *)key, (const char *)text,
                        optional ? AV_TEXTFORMAT_PRINT_STRING_OPTIONAL : 0);
    return true;
}

bool ff_vive_field_string(uint64_t out, const uint8_t *key, size_t key_size, uint64_t address, uint64_t optional)
{
    avtext_print_string(ff_vive_field_context(out), (const char *)key, (const char *)(uintptr_t)address,
                        optional ? AV_TEXTFORMAT_PRINT_STRING_OPTIONAL : 0);
    return true;
}

bool ff_vive_field_decimal(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value)
{
    char text[32];
    snprintf(text, sizeof(text), "%"PRId64, (int64_t)value);
    avtext_print_string(ff_vive_field_context(out), (const char *)key, text, 0);
    return true;
}

bool ff_vive_field_unit(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value, uint64_t unit)
{
    avtext_print_unit_integer(ff_vive_field_context(out), (const char *)key, (int64_t)value, (const char *)(uintptr_t)unit);
    return true;
}

bool ff_vive_field_character(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value)
{
    const char text[] = { (char)value, 0 };
    avtext_print_string(ff_vive_field_context(out), (const char *)key, text, 0);
    return true;
}
#endif
