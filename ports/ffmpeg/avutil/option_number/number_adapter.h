/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_opt_number.h"
#include "libavutil/intfloat.h"

bool ff_vive_number_load32(uint64_t address, uint64_t *value)
{
    uint32_t w;
    memcpy(&w, (const void *)(uintptr_t)address, sizeof(w));
    *value = w;
    return true;
}
bool ff_vive_number_load64(uint64_t address, uint64_t *value)
{
    memcpy(value, (const void *)(uintptr_t)address, sizeof(*value));
    return true;
}
bool ff_vive_number_load_q(uint64_t address, uint64_t *n, uint64_t *d)
{
    AVRational q = *(const AVRational *)(uintptr_t)address;
    *n = (uint64_t)(int64_t)q.num;
    *d = (uint64_t)(int64_t)q.den;
    return true;
}
bool ff_vive_number_store32(uint64_t address, uint64_t value)
{
    uint32_t w = value;
    memcpy((void *)(uintptr_t)address, &w, sizeof(w));
    return true;
}
bool ff_vive_number_store64(uint64_t address, uint64_t value)
{
    memcpy((void *)(uintptr_t)address, &value, sizeof(value));
    return true;
}
bool ff_vive_number_store_q(uint64_t address, uint64_t n, uint64_t d)
{
    *(AVRational *)(uintptr_t)address = (AVRational){(int32_t)n, (int32_t)d};
    return true;
}
bool ff_vive_number_constant(uint64_t descriptor, uint64_t *value)
{
    *value = (uint64_t)((const AVOption *)(uintptr_t)descriptor)->default_val.i64;
    return true;
}
bool ff_vive_number_reduce(uint64_t bits, uint64_t limit, uint64_t *n, uint64_t *d)
{
    AVRational q = av_d2q(av_int2double(bits), (int)limit);
    *n = (uint64_t)(int64_t)q.num;
    *d = (uint64_t)(int64_t)q.den;
    return true;
}
bool ff_vive_number_report_range(uint64_t object, uint64_t descriptor, uint64_t raw)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR, "Value %f for parameter '%s' out of range [%g - %g]\n",
           av_int2double(raw), o->name, o->min, o->max);
    return true;
}
bool ff_vive_number_report_flag(uint64_t object, uint64_t descriptor, uint64_t raw)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR,
           "Value %f for parameter '%s' is not a valid set of 32bit integer flags\n",
           av_int2double(raw), o->name);
    return true;
}
bool ff_vive_number_properties(uint64_t descriptor, uint64_t *kind, uint64_t *low,
                               uint64_t *high, uint64_t *offset)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    *kind = o->type;
    *low = av_double2int(o->min);
    *high = av_double2int(o->max);
    *offset = (uint64_t)(int64_t)o->offset;
    return true;
}
bool ff_vive_number_lookup(uint64_t object, uint64_t name, uint64_t flags, uint64_t *option, uint64_t *target)
{
    void *obj = NULL;
    *option = (uintptr_t)av_opt_find2((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                      NULL, 0, (int)flags, &obj);
    *target = (uintptr_t)obj;
    return true;
}
bool ff_vive_number_prepare(uint64_t object, uint64_t name, uint64_t flags, uint64_t required,
                            uint64_t *status, uint64_t *option, uint64_t *field)
{
    void *dst = NULL;
    const AVOption *o = NULL;
    *status = (uint64_t)(int64_t)opt_set_init((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                              (int)flags, (int)required, NULL, &o, &dst);
    *option = (uintptr_t)o;
    *field = (uintptr_t)dst;
    return true;
}
