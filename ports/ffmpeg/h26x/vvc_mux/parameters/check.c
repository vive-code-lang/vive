/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavformat/vvc.c"
#include <vvc_mux_parameters.h>

typedef int ParseParameter(GetBitContext *, VVCDecoderConfigurationRecord *);

static int compare(const uint8_t *data, unsigned size, unsigned type, unsigned seed)
{
    ParseParameter *const original[] = { vvcc_parse_vps, vvcc_parse_sps, vvcc_parse_pps };
    ParseParameter *const surface[] = { vive_vvcc_parse_vps, vive_vvcc_parse_sps, vive_vvcc_parse_pps };
    VVCDecoderConfigurationRecord old, checked;
    GetBitContext a, b;
    int r, s;
    vvcc_init(&old);
    old.num_sublayers = seed % VVC_MAX_SUBLAYERS + 1;
    old.ptl.general_profile_idc = seed % 128;
    old.ptl.general_tier_flag = seed & 1;
    old.ptl.general_level_idc = seed;
    old.ptl.ptl_frame_only_constraint_flag = (seed >> 1) & 1;
    old.ptl.ptl_multilayer_enabled_flag = (seed >> 2) & 1;
    old.ptl.ptl_num_sub_profiles = seed % 8;
    old.max_picture_width = seed * 3;
    old.max_picture_height = seed * 2;
    memset(old.ptl.sublayer_level_idc, seed, sizeof(old.ptl.sublayer_level_idc));
    memset(old.ptl.ptl_sublayer_level_present_flag, 1, sizeof(old.ptl.ptl_sublayer_level_present_flag));
    memset(old.ptl.general_constraint_info, ~seed, sizeof(old.ptl.general_constraint_info));
    memset(old.ptl.general_sub_profile_idc, seed, sizeof(old.ptl.general_sub_profile_idc));
    checked = old;
    if (init_get_bits8(&a, data, size) < 0)
        return 2;
    skip_bits(&a, 16);
    b = a;
    r = original[type](&a, &old);
    s = surface[type](&b, &checked);
    if (r == s && get_bits_count(&a) == get_bits_count(&b) &&
        !memcmp(&old, &checked, sizeof(old)))
        return 0;
    fprintf(stderr, "kind %u bytes %u seed %u rc %d/%d cursor %d/%d\n",
            type + 14, size, seed, r, s, get_bits_count(&a), get_bits_count(&b));
    for (size_t i = 0; i < sizeof(old); i++) {
        uint8_t a = ((uint8_t *)&old)[i], b = ((uint8_t *)&checked)[i];
        if (a != b)
            fprintf(stderr, "record[%zu]: %u/%u\n", i, a, b);
    }
    return 1;
}

int main(void)
{
    uint8_t header[6];
    unsigned n = 0;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned size = AV_RB32(header);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 2;
        if (compare(data, size, header[4], header[5])) {
            fprintf(stderr, "case %u\n", n);
            return 1;
        }
        av_free(data);
        n++;
    }
    printf("%u matching VVC parameter reads\n", n);
    return ferror(stdin) || ferror(stdout);
}
