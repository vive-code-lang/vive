/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_gamma.h>

bool ff_vive_sws_gamma_allocate(uint64_t table, uint64_t *slot)
{
    GammaContext *instance = av_malloc(sizeof(*instance));
    if (instance)
        instance->table = (uint16_t *)(uintptr_t)table;
    *slot = (uintptr_t)instance;
    return true;
}

bool ff_vive_sws_gamma_lend(uint64_t descriptor, uint64_t index)
{
    const SwsFilterDescriptor *desc = (void *)(uintptr_t)descriptor;
    const SwsPlane *plane = &desc->src->plane[0];
    const GammaContext *instance = desc->instance;
    uint8_t *row = plane->line[(ptrdiff_t)index - plane->sliceY];
    return vive_sws_gamma_pixels((const uint8_t *)instance->table, 65536 * sizeof(uint16_t),
                                 row, (size_t)desc->src->width * 8, AV_HAVE_BIGENDIAN);
}

static int vive_gamma_convert(SwsInternal *c, SwsFilterDescriptor *desc, int start, int count)
{
    av_assert0(vive_sws_gamma_rows((uintptr_t)desc, start, count));
    return count;
}

bool ff_vive_sws_gamma_install(uint64_t descriptor, uint64_t slice, uint64_t slot)
{
    SwsFilterDescriptor *desc = (void *)(uintptr_t)descriptor;
    desc->instance = (void *)(uintptr_t)slot;
    desc->src = (void *)(uintptr_t)slice;
    desc->dst = NULL;
    desc->process = vive_gamma_convert;
    return true;
}

int ff_init_gamma_convert(SwsFilterDescriptor *desc, SwsSlice *src, uint16_t *table)
{
    uint64_t status;
    av_assert0(vive_sws_gamma_init((uintptr_t)desc, (uintptr_t)src, (uintptr_t)table,
                                   (uint64_t)(int64_t)AVERROR(ENOMEM), &status));
    return (int)status;
}
