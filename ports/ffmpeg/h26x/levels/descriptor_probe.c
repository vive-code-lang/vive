/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include <stdio.h>
#include <string.h>

#ifdef LEVELS_AVC
#define h264_levels baseline_avc
#include LEVELS_ORIGINAL
#undef h264_levels
#include <avc_level_descriptors.h>

int check_avc_descriptors(void);
int check_avc_descriptors(void)
{
    if (sizeof(baseline_avc) != sizeof(h264_levels) ||
        memcmp(baseline_avc, h264_levels, sizeof(h264_levels)))
        return -1;
    printf("%zu complete native AVC level descriptors match\n", FF_ARRAY_ELEMS(h264_levels));
    return 0;
}
#else
#define h265_levels baseline_hevc
#define h265_profiles baseline_profiles
#include LEVELS_ORIGINAL
#undef h265_levels
#undef h265_profiles
#include <hevc_level_descriptors.h>

int check_hevc_descriptors(void);
int check_hevc_descriptors(void)
{
    const size_t offset = offsetof(H265ProfileDescriptor, profile_idc);
    if (sizeof(baseline_hevc) != sizeof(h265_levels) || sizeof(baseline_profiles) != sizeof(h265_profiles) ||
        memcmp(baseline_hevc, h265_levels, sizeof(h265_levels)))
        return -1;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(h265_profiles); i++) {
        const H265ProfileDescriptor *a = &baseline_profiles[i], *b = &h265_profiles[i];
        if (strcmp(a->name, b->name) || memcmp((const char *)a + offset, (const char *)b + offset,
                                               sizeof(*a) - offset)) {
            fprintf(stderr, "HEVC descriptor %zu (%s) differs\n", i, a->name);
            return -1;
        }
    }
    printf("%zu complete native HEVC levels and %zu profile names and numeric descriptors match\n",
           FF_ARRAY_ELEMS(h265_levels), FF_ARRAY_ELEMS(h265_profiles));
    return 0;
}
#endif
