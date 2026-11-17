/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tak_decode_exports.h"

static void tak_ls(const int32_t *a, int32_t *b, int n)
{
    vive_tak_stereo((uint8_t *)a, (size_t)n * 4, (uint8_t *)b, (size_t)n * 4, n, 1, 0, 0, HAVE_BIGENDIAN);
}
static void tak_sr(int32_t *a, const int32_t *b, int n)
{
    vive_tak_stereo((uint8_t *)a, (size_t)n * 4, (uint8_t *)b, (size_t)n * 4, n, 2, 0, 0, HAVE_BIGENDIAN);
}
static void tak_sm(int32_t *a, int32_t *b, int n)
{
    vive_tak_stereo((uint8_t *)a, (size_t)n * 4, (uint8_t *)b, (size_t)n * 4, n, 3, 0, 0, HAVE_BIGENDIAN);
}
static void tak_sf(int32_t *a, const int32_t *b, int n, int shift, int factor)
{
    vive_tak_stereo((uint8_t *)a, (size_t)n * 4, (uint8_t *)b, (size_t)n * 4, n, 5, shift, (uint64_t)(int64_t)factor, HAVE_BIGENDIAN);
}
av_cold void ff_takdsp_init(TAKDSPContext *dsp)
{
    *dsp = (TAKDSPContext){.decorrelate_ls=tak_ls, .decorrelate_sr=tak_sr, .decorrelate_sm=tak_sm, .decorrelate_sf=tak_sf};
}
