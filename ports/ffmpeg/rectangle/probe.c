/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#undef HAVE_FAST_64BIT
#define HAVE_FAST_64BIT RECTANGLE_WIDE
#include "libavcodec/rectangle.h"
#include "rectangle_adapter.h"
#include <stdio.h>

static uint32_t random_word(uint32_t *seed)
{
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    return *seed;
}

int main(void)
{
    _Alignas(64) uint8_t original[1024], checked[1024];
    size_t observations = 0;
    uint32_t seed = 93276812;
    for (int unit = 1; unit <= 4; unit *= 2)
    for (int cells = 1; cells <= 4; cells *= 2) {
        int width = cells * unit;
        if (width == 1) continue;
        for (int height = 1; height <= 4; height++)
        for (int spacing = -7; spacing <= 7; spacing++)
        for (int trial = 0; trial < 40; trial++) {
            int pitch = spacing * width;
            int rows = height == 2 ? 2 : height == 1 && width != 16 ? 1 : 4;
#if defined(ASSERT_LEVEL) && ASSERT_LEVEL >= 2
            if (rows != height) continue;
#endif
            int start = 32 + (pitch < 0 ? -(rows - 1) * pitch : 0);
            uint32_t value = trial == 0 ? 0 : trial == 1 ? UINT32_MAX : random_word(&seed);
            for (size_t i = 0; i < sizeof(original); i++) original[i] = random_word(&seed);
            memcpy(checked, original, sizeof(checked));
            fill_rectangle(original + start, cells, height, pitch / unit, value, unit);
            ff_vive_rectangle(checked + start, width, height, pitch, value, unit);
            if (memcmp(original, checked, sizeof(original))) {
                fprintf(stderr, "unit %d width %d height %d pitch %d val %08x\n",
                        unit, width, height, pitch, value);
                return 1;
            }
            observations++;
        }
    }
    printf("%zu identical rectangles with %s packing and positive, negative and zero pitch\n",
           observations, RECTANGLE_WIDE ? "64-bit" : "32-bit");
}
