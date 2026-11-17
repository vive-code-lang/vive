/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_defaults.h"
#include "libavutil/intfloat.h"

bool ff_vive_defaults_next(uint64_t object, uint64_t previous, uint64_t *option,
                           uint64_t *kind, uint64_t *flags, uint64_t *offset)
{
    const AVOption *o = av_opt_next((void *)(uintptr_t)object, (const AVOption *)(uintptr_t)previous);
    *option = (uintptr_t)o;
    *kind = o ? o->type : 0;
    *flags = o ? (unsigned)o->flags : 0;
    *offset = o ? (uint64_t)(int64_t)o->offset : 0;
    return true;
}
bool ff_vive_defaults_raw(uint64_t option, uint64_t *bits)
{
    const AVOption *o = (const AVOption *)(uintptr_t)option;
    memcpy(bits, &o->default_val, sizeof(*bits));
    return true;
}
bool ff_vive_defaults_text(uint64_t option, uint64_t *text)
{
    *text = (uintptr_t)((const AVOption *)(uintptr_t)option)->default_val.str;
    return true;
}
bool ff_vive_defaults_array(uint64_t option, uint64_t *text, uint64_t *sep)
{
    const AVOption *o = (const AVOption *)(uintptr_t)option;
    *text = o->default_val.arr ? (uintptr_t)o->default_val.arr->def : 0;
    *sep = opt_array_sep(o);
    return true;
}
bool ff_vive_defaults_set_array(uint64_t object, uint64_t option, uint64_t text, uint64_t field)
{
    void *obj = (void *)(uintptr_t)object;
    opt_set_array(obj, obj, (const AVOption *)(uintptr_t)option,
                  (const char *)(uintptr_t)text, (void *)(uintptr_t)field);
    return true;
}
bool ff_vive_defaults_number(uint64_t object, uint64_t option, uint64_t field,
                             uint64_t bits, uint64_t den, uint64_t factor)
{
    write_number((void *)(uintptr_t)object, (const AVOption *)(uintptr_t)option,
                 (void *)(uintptr_t)field, av_int2double(bits), (int32_t)den, (int64_t)factor);
    return true;
}
bool ff_vive_defaults_rational(uint64_t bits, uint64_t *num, uint64_t *den)
{
    AVRational q = av_d2q(av_int2double(bits), INT_MAX);
    *num = (uint64_t)(int64_t)q.num;
    *den = (uint64_t)(int64_t)q.den;
    return true;
}
bool ff_vive_defaults_unknown(uint64_t object, uint64_t option)
{
    const AVOption *o = (const AVOption *)(uintptr_t)option;
    av_log((void *)(uintptr_t)object, AV_LOG_DEBUG,
           "AVOption type %d of option %s not implemented yet\n", o->type, o->name);
    return true;
}
#define VIVE_DEFAULT_SET(NAME, FN) \
bool ff_vive_defaults_##NAME(uint64_t object, uint64_t option, uint64_t text, uint64_t field) \
{ \
    FN((void *)(uintptr_t)object, (const AVOption *)(uintptr_t)option, \
       (const char *)(uintptr_t)text, (void *)(uintptr_t)field); \
    return true; \
}
VIVE_DEFAULT_SET(string, set_string)
VIVE_DEFAULT_SET(binary, set_string_binary)
VIVE_DEFAULT_SET(dictionary, set_string_dict)
VIVE_DEFAULT_SET(image, set_string_image_size)
VIVE_DEFAULT_SET(rate, set_string_video_rate)
VIVE_DEFAULT_SET(color, set_string_color)
VIVE_DEFAULT_SET(layout, set_string_channel_layout)
#undef VIVE_DEFAULT_SET

#include "compare_adapter.h"
