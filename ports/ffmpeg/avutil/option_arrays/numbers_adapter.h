/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"

bool ff_vive_arr_load32(uint64_t field, uint64_t *value)
{
    uint32_t raw;
    memcpy(&raw, ARR_PTR(field), sizeof(raw));
    *value = raw;
    return true;
}
bool ff_vive_arr_load64(uint64_t field, uint64_t *value)
{
    memcpy(value, ARR_PTR(field), sizeof(*value));
    return true;
}
bool ff_vive_arr_rational(uint64_t field, uint64_t *n, uint64_t *d)
{
    AVRational q = *(const AVRational *)ARR_PTR(field);
    *n = (int64_t)q.num;
    *d = (int64_t)q.den;
    return true;
}
bool ff_vive_arr_store64(uint64_t field, uint64_t raw)
{
    memcpy(ARR_PTR(field), &raw, sizeof(raw));
    return true;
}
bool ff_vive_arr_put_q(uint64_t field, uint64_t n, uint64_t d)
{
    *(AVRational *)ARR_PTR(field) = (AVRational){(int32_t)n, (int32_t)d};
    return true;
}
bool ff_vive_arr_to_q(uint64_t raw, uint64_t *n, uint64_t *d)
{
    AVRational q = double_to_rational(av_int2double(raw));
    *n = (int64_t)q.num;
    *d = (int64_t)q.den;
    return true;
}
bool ff_vive_arr_read_num(uint64_t option, uint64_t field, uint64_t *code, uint64_t *raw,
                          uint64_t *divisor, uint64_t *integer)
{
    double num = 1.0;
    int den = 1;
    int64_t factor = 1;
    *code = (int64_t)read_number(ARR_PTR(option), ARR_PTR(field), &num, &den, &factor);
    *raw = av_double2int(num);
    *divisor = (int64_t)den;
    *integer = factor;
    return true;
}
bool ff_vive_arr_write_num(uint64_t object, uint64_t option, uint64_t field, uint64_t raw,
                           uint64_t den, uint64_t integer, uint64_t *code)
{
    *code = (int64_t)write_number(ARR_PTR(object), ARR_PTR(option), ARR_PTR(field),
                                  av_int2double(raw), (int32_t)den, (int64_t)integer);
    return true;
}
bool ff_vive_arr_bounds(uint64_t option, uint64_t *low, uint64_t *high)
{
    const AVOption *o = ARR_PTR(option);
    *low = av_double2int(o->min);
    *high = av_double2int(o->max);
    return true;
}
bool ff_vive_arr_range_error(uint64_t object, uint64_t option, uint64_t index, uint64_t raw)
{
    const AVOption *o = ARR_PTR(option);
    av_log(ARR_PTR(object), AV_LOG_ERROR,
           "Cannot set array element %u for parameter '%s': value %f out of range [%g - %g]\n",
           (unsigned)index, o->name, av_int2double(raw), o->min, o->max);
    return true;
}
