/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libswscale/swscale_internal.h"
extern int swk_test_type, swk_test_index, swk_test_visits;

static int swk_fails(int kind)
{
    return swk_test_type == kind && ++swk_test_visits == swk_test_index;
}
static int swk_test_image(uint8_t *p[4], int stride[4], int w, int h, enum AVPixelFormat fmt, int align)
{
    return swk_fails(1) ? AVERROR(ENOMEM) : av_image_alloc(p,stride,w,h,fmt,align);
}
static void *swk_test_malloc(size_t bytes)
{
    if (bytes == 65536*sizeof(uint16_t) && swk_fails(2)) return NULL;
    return av_malloc(bytes);
}
static int swk_test_filters(SwsInternal *c)
{
    if (c->is_internal_gamma && swk_fails(3)) return AVERROR(ERANGE);
    return ff_init_filters(c);
}
#define av_image_alloc swk_test_image
#define av_malloc swk_test_malloc
#define ff_init_filters swk_test_filters
