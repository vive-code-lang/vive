/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/dovi_rpu.h"
#include "libavcodec/put_golomb.h"
#include "original_extensions.h"
#include "vive_dovi_encoder_bits_adapter.h"
#include "vive_dovi_encoder_rational_adapter.h"
#include "vive_dovi_encoder_extensions_adapter.h"

static uint32_t seed = 0xa14196;
static unsigned next_bits(int n)
{
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return seed & ((1u << n) - 1);
}

static void prime(AVDOVIDmData *dm, int level, int shape)
{
    dm->level = level;
    switch (level) {
    case 1: dm->l1 = (AVDOVIDmLevel1){ next_bits(12), next_bits(12), next_bits(12) }; break;
    case 2: dm->l2 = (AVDOVIDmLevel2){ next_bits(12), next_bits(12), next_bits(12), next_bits(12),
                next_bits(12), next_bits(12), (int)next_bits(13) - 4096 }; break;
    case 3: dm->l3 = (AVDOVIDmLevel3){ next_bits(12), next_bits(12), next_bits(12) }; break;
    case 4: dm->l4 = (AVDOVIDmLevel4){ next_bits(12), next_bits(12) }; break;
    case 5: dm->l5 = (AVDOVIDmLevel5){ next_bits(13), next_bits(13), next_bits(13), next_bits(13) }; break;
    case 6: dm->l6 = (AVDOVIDmLevel6){ next_bits(16), next_bits(16), next_bits(16), next_bits(16) }; break;
    case 8:
        dm->l8 = (AVDOVIDmLevel8){ .target_display_index = next_bits(8), .trim_slope = next_bits(12),
            .trim_offset = next_bits(12), .trim_power = next_bits(12), .trim_chroma_weight = next_bits(12),
            .trim_saturation_gain = next_bits(12), .ms_weight = next_bits(12) };
        if (shape == 1) dm->l8.target_mid_contrast = 1 + next_bits(11);
        if (shape == 2) dm->l8.clip_trim = 1 + next_bits(11);
        if (shape >= 3 && shape < 9) dm->l8.saturation_vector_field[shape - 3] = 1 + next_bits(7);
        if (shape >= 9 && shape < 15) dm->l8.hue_vector_field[shape - 9] = 1 + next_bits(7);
        break;
    case 9:
    case 10: {
        AVColorPrimariesDesc *c;
        if (level == 9) {
            dm->l9.source_primary_index = next_bits(8);
            c = &dm->l9.source_display_primaries;
        } else {
            dm->l10.target_display_index = next_bits(8);
            dm->l10.target_max_pq = next_bits(12);
            dm->l10.target_min_pq = next_bits(12);
            dm->l10.target_primary_index = next_bits(8);
            c = &dm->l10.target_display_primaries;
        }
        AVRational *coords[] = { &c->prim.r.x, &c->prim.r.y, &c->prim.g.x, &c->prim.g.y,
                                &c->prim.b.x, &c->prim.b.y, &c->wp.x, &c->wp.y };
        AVRational values[] = { {0, 0}, { -1, 65535 }, { 69, 0 }, { -787, 32767 },
                                { 39, 911 }, { -3, 4 } };
        if (shape)
            *coords[(shape - 1) % 8] = values[1 + ((shape - 1) / 8) % 5];
        break;
    }
    case 11:
        dm->l11.content_type = next_bits(8);
        dm->l11.whitepoint = next_bits(4);
        dm->l11.reference_mode_flag = next_bits(1);
        break;
    case 254: dm->l254 = (AVDOVIDmLevel254){ next_bits(8), next_bits(8) }; break;
    case 255:
        dm->l255.dm_run_mode = next_bits(8);
        dm->l255.dm_run_version = next_bits(8);
        for (int i = 0; i < 4; i++) dm->l255.dm_debug[i] = next_bits(8);
        break;
    }
}

int main(void)
{
    const int levels[] = { 1,2,3,4,5,6,8,9,10,11,254,255,0,7,32,253 };
    unsigned cases = 0, emitted = 0, bytes = 0;
    for (int level = 0; level < FF_ARRAY_ELEMS(levels); level++)
        for (int shape = 0; shape <= 40; shape++)
            for (int start = 0; start < 8; start++)
                for (int version = 1; version <= 2; version++) {
                    uint8_t old[64], fresh[64];
                    PutBitContext a, b;
                    AVDOVIDmData dm = { 0 };
                    prime(&dm, levels[level], shape);
                    memset(old, 0x35, sizeof(old));
                    memcpy(fresh, old, sizeof(old));
                    init_put_bits(&a, old, sizeof(old));
                    init_put_bits(&b, fresh, sizeof(fresh));
                    unsigned prefix = next_bits(start);
                    put_bits(&a, start, prefix);
                    put_bits(&b, start, prefix);
                    (version == 1 ? generate_ext_v1 : generate_ext_v2)(&a, &dm);
                    av_assert0(vive_dovi_encode_extension((uintptr_t)&b, (uintptr_t)&dm, version));
                    av_assert0(put_bits_count(&a) == put_bits_count(&b));
                    emitted += put_bits_count(&a) > start;
                    put_bits(&a, 13, 0x1234);
                    put_bits(&b, 13, 0x1234);
                    flush_put_bits(&a);
                    flush_put_bits(&b);
                    av_assert0(!memcmp(old, fresh, sizeof(old)));
                    bytes += put_bytes_output(&a);
                    cases++;
                }
    printf("extension_states=%u emitted=%u serialized_bytes=%u\n", cases, emitted, bytes);
    return 0;
}
