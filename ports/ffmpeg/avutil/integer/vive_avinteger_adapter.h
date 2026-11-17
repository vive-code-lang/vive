/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avconfig.h"
#include <vive_avinteger.h>

/* AVInteger is passed and returned by value. These copies preserve its native
 * uint16 array representation without imposing a uint64 alignment requirement. */
typedef struct AvintWords { uint64_t v[2]; } AvintWords;

static AvintWords avint_load(AVInteger value)
{
    AvintWords words;
    memcpy(words.v, value.v, sizeof(words.v));
    return words;
}

static AVInteger avint_store(AvintWords words)
{
    AVInteger result;
    memcpy(result.v, words.v, sizeof(words.v));
    return result;
}

static AVInteger avint_binary(AVInteger a, AVInteger b, ViveAvintBinary *arithmetic)
{
    AvintWords x = avint_load(a), y = avint_load(b), result;
    arithmetic(x.v[0], x.v[1], y.v[0], y.v[1], AV_HAVE_BIGENDIAN, &result.v[0], &result.v[1]);
    return avint_store(result);
}

AVInteger av_add_i(AVInteger a, AVInteger b) { return avint_binary(a, b, vive_avint_add); }
AVInteger av_sub_i(AVInteger a, AVInteger b) { return avint_binary(a, b, vive_avint_sub); }
AVInteger av_mul_i(AVInteger a, AVInteger b) { return avint_binary(a, b, vive_avint_mul); }

int av_log2_i(AVInteger a)
{
    AvintWords x = avint_load(a);
    uint64_t result;
    vive_avint_log2(x.v[0], x.v[1], AV_HAVE_BIGENDIAN, &result);
    return (int)result;
}

int av_cmp_i(AVInteger a, AVInteger b)
{
    AvintWords x = avint_load(a), y = avint_load(b);
    uint64_t order;
    vive_avint_cmp(x.v[0], x.v[1], y.v[0], y.v[1], AV_HAVE_BIGENDIAN, &order);
    return (int)order;
}

AVInteger av_shr_i(AVInteger a, int shift)
{
    AvintWords x = avint_load(a), result;
    vive_avint_shift(x.v[0], x.v[1], (int64_t)shift, AV_HAVE_BIGENDIAN, &result.v[0], &result.v[1]);
    return avint_store(result);
}

AVInteger av_mod_i(AVInteger *quotient, AVInteger a, AVInteger b)
{
    AvintWords x = avint_load(a), y = avint_load(b), q, r;
    vive_avint_divmod(x.v[0], x.v[1], y.v[0], y.v[1], AV_HAVE_BIGENDIAN,
                      &q.v[0], &q.v[1], &r.v[0], &r.v[1]);
    if (quotient) *quotient = avint_store(q);
    return avint_store(r);
}

AVInteger av_div_i(AVInteger a, AVInteger b)
{
    AVInteger q;
    av_mod_i(&q, a, b);
    return q;
}

AVInteger av_int2i(int64_t value)
{
    AvintWords result;
    vive_avint_from64((uint64_t)value, AV_HAVE_BIGENDIAN, &result.v[0], &result.v[1]);
    return avint_store(result);
}

int64_t av_i2int(AVInteger a)
{
    uint64_t value;
    vive_avint_to64(avint_load(a).v[0], AV_HAVE_BIGENDIAN, &value);
    return (int64_t)value;
}
