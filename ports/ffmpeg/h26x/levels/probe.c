/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/h264_levels.h"
#include "libavcodec/h265_profile_level.h"

int check_avc_descriptors(void);
int check_hevc_descriptors(void);

const H264LevelDescriptor *stock_avc(int, int64_t, int, int, int, int);
const H265ProfileDescriptor *stock_profile(const H265RawProfileTierLevel *);
const H265LevelDescriptor *stock_hevc(const H265RawProfileTierLevel *, int64_t, int, int, int, int, int, int);

static uint32_t state = 264265;
static unsigned draw(unsigned range)
{
    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
    return (state >> 4) % range;
}

static int same_name(const char *a, const char *b)
{
    return a && b ? !strcmp(a, b) : a == b;
}

int main(void)
{
    if (check_avc_descriptors() || check_hevc_descriptors())
        return 4;
    const int profiles[] = { 0, 66, 77, 88, 100, 110, 122, 244, 44, 255 };
    const int sizes[] = { -16, -1, 0, 1, 16, 31, 64, 176, 720, 1080, 2048, 4320, 8192 };
    const int bitrates[] = { -1, 0, 64000, 76801, 120000, 2000000, 50000000, 360000000 };
    unsigned avc = 0, hevc = 0, profile = 0;
    for (size_t p = 0; p < FF_ARRAY_ELEMS(profiles); p++)
        for (size_t x = 0; x < FF_ARRAY_ELEMS(sizes); x++)
            for (size_t y = 0; y < FF_ARRAY_ELEMS(sizes); y++)
                for (size_t r = 0; r < FF_ARRAY_ELEMS(bitrates); r++) {
                    int fps = draw(96), dpb = draw(24);
                    const H264LevelDescriptor *a = stock_avc(profiles[p], bitrates[r], fps, sizes[x], sizes[y], dpb);
                    const H264LevelDescriptor *b = ff_h264_guess_level(profiles[p], bitrates[r], fps, sizes[x], sizes[y], dpb);
                    if (!same_name(a ? a->name : NULL, b ? b->name : NULL) ||
                        (a && (a->level_idc != b->level_idc || a->constraint_set3_flag != b->constraint_set3_flag)))
                        return 1;
                    avc++;
                }
    for (unsigned i = 0; i < 32768; i++) {
        int flags = i & 1023;
        H265RawProfileTierLevel p = {0};
        p.general_profile_space = i % 31 == 0;
        p.general_tier_flag = i & 1;
        p.general_profile_idc = (i >> 10) % 10;
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(p.general_profile_compatibility_flag); j++)
            p.general_profile_compatibility_flag[j] = i & 1024 ? 1 : draw(2);
#define FLAG(name, bit) p.general_##name##_constraint_flag = ((flags >> (bit)) & 1)
        FLAG(max_14bit, 0); FLAG(max_12bit, 1); FLAG(max_10bit, 2); FLAG(max_8bit, 3);
        FLAG(max_422chroma, 4); FLAG(max_420chroma, 5); FLAG(max_monochrome, 6); FLAG(intra, 7);
        FLAG(one_picture_only, 8); FLAG(lower_bit_rate, 9);
#undef FLAG
        const H265ProfileDescriptor *ref = stock_profile(&p), *got = ff_h265_get_profile(&p);
        if (!same_name(ref ? ref->name : NULL, got ? got->name : NULL))
            return 2;
        profile++;
        for (int supplied = 0; supplied < 2; supplied++) {
            const H265RawProfileTierLevel *ptl = supplied ? &p : NULL;
            int width = sizes[draw(FF_ARRAY_ELEMS(sizes))], height = sizes[draw(FF_ARRAY_ELEMS(sizes))];
            int rate = bitrates[draw(FF_ARRAY_ELEMS(bitrates))];
            int slices = (int)draw(150) - 1, rows = (int)draw(15) - 1;
            int cols = (int)draw(14) - 1, dpb = (int)draw(20) - 1;
            const H265LevelDescriptor *a = stock_hevc(ptl, rate, width, height, slices, rows, cols, dpb);
            const H265LevelDescriptor *b = ff_h265_guess_level(ptl, rate, width, height, slices, rows, cols, dpb);
            if (!same_name(a ? a->name : NULL, b ? b->name : NULL)) {
                fprintf(stderr, "HEVC case %u (%d, %d): %s vs %s\n", i, width, height,
                        a ? a->name : "none", b ? b->name : "none");
                return 3;
            }
            hevc++;
        }
    }
    printf("%u AVC levels, %u HEVC profiles, %u HEVC levels matched\n", avc, profile, hevc);
    return 0;
}
