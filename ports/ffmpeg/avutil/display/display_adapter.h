/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_display.h>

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
