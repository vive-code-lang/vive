/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile the original static syntax functions and the generated readers into
 * the same process. Both receive identical input, parameter sets and state. */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavformat/hevc.c"
#include <hevc_mux_parameters.h>

static int compare(const uint8_t *data, int size, int type, unsigned seed,
                   unsigned layer, unsigned vps_count)
{
    typedef int (*Parse)(GetBitContext *, HVCCNALUnit *, HEVCDecoderConfigurationRecord *);
    const Parse stock[] = { hvcc_parse_vps, hvcc_parse_sps, hvcc_parse_pps };
    const Parse checked[] = { vive_hvcc_parse_vps, vive_hvcc_parse_sps, vive_hvcc_parse_pps };
    HEVCDecoderConfigurationRecord a, b;
    HVCCNALUnit old_vps[16] = { 0 };
    HVCCNALUnit na = { .nuh_layer_id = layer, .parameter_set_id = 203,
                       .vps_max_sub_layers_minus1 = 197 }, nb;
    GetBitContext ga, gb;
    int ra, rb;

    for (unsigned i = 0; i < vps_count; i++) {
        old_vps[i].parameter_set_id = i;
        old_vps[i].vps_max_sub_layers_minus1 = (seed + i) % HEVC_MAX_SUB_LAYERS;
    }
    hvcc_init(&a);
    a.arrays[VPS_INDEX].nal = old_vps;
    a.arrays[VPS_INDEX].numNalus = vps_count;
    a.general_tier_flag = seed & 1;
    a.general_level_idc = seed;
    a.general_profile_idc = seed % 32;
    a.min_spatial_segmentation_idc = seed & 2 ? 4097 : seed;
    a.numTemporalLayers = seed % 8;
    a.alpha_layer_nuh_id = seed % 64;
    b = a;
    nb = na;
    if (init_get_bits8(&ga, data, size) < 0)
        return 2;
    skip_bits(&ga, 16);
    gb = ga;
    ra = stock[type](&ga, &na, &a);
    rb = checked[type](&gb, &nb, &b);
    if (ra == rb && get_bits_count(&ga) == get_bits_count(&gb) &&
        !memcmp(&a, &b, sizeof(a)) && !memcmp(&na, &nb, sizeof(na)))
        return 0;
    fprintf(stderr, "type %u, bytes %d, layer %u, rc %d/%d, bit %d/%d, id %d/%d, vps-layers %d/%d\n",
            type + 32, size, layer, ra, rb, get_bits_count(&ga), get_bits_count(&gb),
            na.parameter_set_id, nb.parameter_set_id, na.vps_max_sub_layers_minus1,
            nb.vps_max_sub_layers_minus1);
    for (size_t i = 0; i < sizeof(a); i++) {
        uint8_t va = ((uint8_t *)&a)[i], vb = ((uint8_t *)&b)[i];
        if (va != vb)
            fprintf(stderr, "configuration byte %zu: %u/%u\n", i, va, vb);
    }
    return 1;
}

int main(void)
{
    uint8_t head[8];
    unsigned n = 0;
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        unsigned size = AV_RB32(head);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 2;
        if (compare(data, size, head[4], head[5], head[6], head[7])) {
            fprintf(stderr, "case %u\n", n);
            return 1;
        }
        av_free(data);
        n++;
    }
    printf("%u matching parameter readers\n", n);
    return 0;
}
