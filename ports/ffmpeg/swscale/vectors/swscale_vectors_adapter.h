/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_vectors.h>
#include "libavutil/intfloat.h"
#include <fenv.h>

static size_t swv_bytes(const SwsVector *v)
{
    return (size_t)FFMAX(v->length, 0) * sizeof(*v->coeff);
}

static bool swv_contracts(void)
{
    fenv_t saved;
    feholdexcept(&saved);
    volatile double x = 1.0 + 0x1p-27, y = 1.0 - 0x1p-27;
    volatile double difference = x * y - 1.0;
    fesetenv(&saved);
    return difference == -0x1p-54;
}

bool ff_vive_swv_int32(uint64_t bits, uint64_t *out)
{
    *out = (int64_t)(int)av_int2double(bits);
    return true;
}

bool ff_vive_swv_plot_entry(uint64_t bits, uint64_t columns)
{
    av_log(NULL, AV_LOG_DEBUG, "%1.3f ", av_int2double(bits));
    for (int i = (int)columns; i > 0; i--) av_log(NULL, AV_LOG_DEBUG, " ");
    av_log(NULL, AV_LOG_DEBUG, "|\n");
    return true;
}

SwsVector *sws_allocVec(int length)
{
    if (!vive_swv_allocation(length))
        return NULL;
    SwsVector *v = av_malloc(sizeof(*v));
    if (v) {
        v->length = length;
        v->coeff = av_malloc(swv_bytes(v));
        if (!v->coeff)
            av_freep(&v);
    }
    return v;
}

void sws_freeVec(SwsVector *v)
{
    if (v) {
        av_freep(&v->coeff);
        v->length = 0;
        av_free(v);
    }
}

void sws_freeFilter(SwsFilter *f)
{
    if (f) {
        sws_freeVec(f->lumH);
        sws_freeVec(f->lumV);
        sws_freeVec(f->chrH);
        sws_freeVec(f->chrV);
        av_free(f);
    }
}

static SwsVector *swv_constant(int length, uint64_t bits)
{
    SwsVector *v = sws_allocVec(length);
    if (v)
        av_assert0(vive_swv_fill((uint8_t *)v->coeff, swv_bytes(v), bits, HAVE_BIGENDIAN));
    return v;
}

SwsVector *sws_getGaussianVec(double variance, double quality)
{
    uint64_t n;
    av_assert0(vive_swv_gaussian_size(av_double2int(variance), av_double2int(quality), swv_contracts(), &n));
    SwsVector *v = sws_allocVec((int)n);
    if (v)
        av_assert0(vive_swv_gaussian((uint8_t *)v->coeff, swv_bytes(v),
                                     av_double2int(variance), HAVE_BIGENDIAN));
    return v;
}

void sws_scaleVec(SwsVector *v, double scalar)
{
    av_assert0(vive_swv_scale((uint8_t *)v->coeff, swv_bytes(v), av_double2int(scalar), HAVE_BIGENDIAN));
}

void sws_normalizeVec(SwsVector *v, double height)
{
    av_assert0(vive_swv_normalize((uint8_t *)v->coeff, swv_bytes(v), av_double2int(height), HAVE_BIGENDIAN));
}

bool ff_vive_swv_new(uint64_t length, uint64_t bits, uint64_t *address)
{
    *address = (uintptr_t)swv_constant((int)length, bits);
    return true;
}

bool ff_vive_swv_length(uint64_t address, uint64_t *length)
{
    const SwsVector *v = (const SwsVector *)(uintptr_t)address;
    *length = v->length;
    return true;
}

bool ff_vive_swv_blur(uint64_t raw, uint64_t *address)
{
    *address = (uintptr_t)sws_getGaussianVec(av_int2double(raw), 3.0);
    return true;
}

bool ff_vive_swv_install(uint64_t filter, uint64_t index, uint64_t vector)
{
    SwsFilter *f = (SwsFilter *)(uintptr_t)filter;
    SwsVector **fields[] = { &f->lumH, &f->lumV, &f->chrH, &f->chrV };
    *fields[index] = (SwsVector *)(uintptr_t)vector;
    return true;
}

bool ff_vive_swv_release(uint64_t vector)
{
    sws_freeVec((SwsVector *)(uintptr_t)vector);
    return true;
}

bool ff_vive_swv_scale_handle(uint64_t vector, uint64_t bits)
{
    sws_scaleVec((SwsVector *)(uintptr_t)vector, av_int2double(bits));
    return true;
}

bool ff_vive_swv_adopt(uint64_t address, uint64_t replacement)
{
    SwsVector *original = (SwsVector *)(uintptr_t)address;
    SwsVector *fresh = (SwsVector *)(uintptr_t)replacement;
    av_free(original->coeff);
    *original = *fresh;
    av_free(fresh);
    return true;
}

bool ff_vive_swv_place(uint64_t source, uint64_t destination, uint64_t shift, uint64_t add)
{
    const SwsVector *in = (const SwsVector *)(uintptr_t)source;
    SwsVector *out = (SwsVector *)(uintptr_t)destination;
    return vive_swv_overlay((const uint8_t *)in->coeff, swv_bytes(in),
                            (uint8_t *)out->coeff, swv_bytes(out), shift, add, HAVE_BIGENDIAN);
}

bool ff_vive_swv_poison(uint64_t address)
{
    SwsVector *v = (SwsVector *)(uintptr_t)address;
    return vive_swv_fill((uint8_t *)v->coeff, swv_bytes(v), av_double2int(NAN), HAVE_BIGENDIAN);
}

bool ff_vive_swv_normalize_handle(uint64_t vector)
{
    sws_normalizeVec((SwsVector *)(uintptr_t)vector, 1.0);
    return true;
}

bool ff_vive_swv_validate(uint64_t vector)
{
    SwsVector *v = (SwsVector *)(uintptr_t)vector;
    return vive_swv_without_nan((const uint8_t *)v->coeff, swv_bytes(v), HAVE_BIGENDIAN);
}

bool ff_vive_swv_display(uint64_t vector)
{
    SwsVector *v = (SwsVector *)(uintptr_t)vector;
    return vive_swv_plot((const uint8_t *)v->coeff, swv_bytes(v), HAVE_BIGENDIAN);
}

SwsFilter *sws_getDefaultFilter(float lg, float cg, float ls, float cs, float ch, float cv, int verbose)
{
    SwsFilter *f = av_malloc(sizeof(*f));
    if (!f)
        return NULL;
    *f = (SwsFilter){0};
    if (!vive_swv_default((uintptr_t)f, av_double2int(lg), av_double2int(cg),
                          av_double2int(ls), av_double2int(cs), av_double2int(ch),
                          av_double2int(cv), verbose)) {
        sws_freeFilter(f);
        return NULL;
    }
    return f;
}
