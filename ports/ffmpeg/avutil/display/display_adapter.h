/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_display.h>

bool ff_vive_display_hypot(uint64_t x, uint64_t y, uint64_t *r)
{
    *r = ff_vive_display_bits(hypot(ff_vive_display_double(x), ff_vive_display_double(y)));
    return true;
}
bool ff_vive_display_atan2(uint64_t y, uint64_t x, uint64_t *r)
{
    *r = ff_vive_display_bits(atan2(ff_vive_display_double(y), ff_vive_display_double(x)));
    return true;
}
bool ff_vive_display_sincos(uint64_t x, uint64_t *s, uint64_t *c)
{
    double rad = ff_vive_display_double(x);
    *c = ff_vive_display_bits(cos(rad));
    *s = ff_vive_display_bits(sin(rad));
    return true;
}
bool ff_vive_display_native_i32(uint64_t raw, uint64_t *r)
{
    *r = (uint32_t)(int32_t)ff_vive_display_double(raw);
    return true;
}

double av_display_rotation_get(const int32_t matrix[9])
{
    uint64_t result;
    vive_display_rotation_get((uint32_t)matrix[0], (uint32_t)matrix[1],
                              (uint32_t)matrix[3], (uint32_t)matrix[4], &result);
    return ff_vive_display_double(result);
}

void av_display_rotation_set(int32_t matrix[9], double angle)
{
    vive_display_rotation_set((uint8_t *)matrix, 9 * sizeof(*matrix),
                              ff_vive_display_bits(angle), HAVE_BIGENDIAN);
}

void av_display_matrix_flip(int32_t matrix[9], int hflip, int vflip)
{
    vive_display_matrix_flip((uint8_t *)matrix, 9 * sizeof(*matrix), hflip != 0, vflip != 0, HAVE_BIGENDIAN);
}
