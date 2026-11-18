/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <float.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacenc_quantization.h"
#include "libavcodec/aacenc_utils.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

#define VERIFY(expr) do { if (!(expr)) { fprintf(stderr, "line %d: %s\n", __LINE__, #expr); return 1; } } while (0)

static int cache(AACEncContext *s)
{
    static const struct {
        int step, window, band, scale, cb, rtz, sample, outputs, miss;
        float limit;
    } calls[] = {
        /* Change coefficients and RD limit on hits. Each key component also
         * changes on its own, including generation returning to a prior value. */
        { 0, 7, 15, 255,  1, 0, 0, 0, 1, FLT_MAX },
        { 0, 7, 15, 255,  1, 0, 1, 1, 0, 1.25f },
        { 0, 7, 15, 255,  1, 0, 1, 2, 0, 1.25f },
        { 0, 7, 15, 255,  1, 0, 1, 3, 0, 1.25f },
        { 0, 7, 15, 255,  7, 0, 1, 3, 1, 1.25f },
        { 0, 7, 15, 255,  7, 1, 0, 3, 1, FLT_MAX },
        { 0, 7, 15, 255,  7, 1, 1, 0, 0, 1.25f },
        { 0, 0,  0,   0, 11, 0, 1, 3, 1, 1.25f },
        { 0, 7, 14, 255,  7, 1, 0, 3, 1, FLT_MAX },
        { 0, 7, 15, 254,  7, 1, 0, 3, 1, FLT_MAX },
        { 0, 3,  7, 104, 11, 0, 1, 3, 1, FLT_MAX },
        { 0, 3,  7, 104, 11, 0, 0, 3, 0, 1.25f },
        { 1, 7, 15, 255,  7, 1, 1, 3, 1, 9.5f },
        { 2, 3,  7, 104, 11, 0, 0, 3, 1, FLT_MAX },
    };
    float *data = av_malloc_array(32, sizeof(*data));
    float *scaled = av_malloc_array(32, sizeof(*scaled));
    size_t n = sizeof(s->quantize_band_cost_cache);
    uint8_t *image = av_malloc(n);
    uint8_t *table = (uint8_t *)s->quantize_band_cost_cache;
    VERIFY(data && scaled && image);
    ff_aac_float_common_init();
    ff_aacenc_dsp_init(&s->aacdsp);
    for (int i = 0; i < 32; i++)
        data[i] = i < 16 ? (i - 5) * 0.375f : (i - 20) * 250.0f;
    s->aacdsp.abs_pow34(scaled, data, 32);

    memset(table, 0xa5, n);
    memcpy(image, table, n);
    s->quantize_band_cost_cache_generation = 65534;
    ff_quantize_band_cost_cache_init(s);
    VERIFY(s->quantize_band_cost_cache_generation == 65535 && !memcmp(table, image, n));
    ff_quantize_band_cost_cache_init(s);
    memset(image, 0, n);
    VERIFY(s->quantize_band_cost_cache_generation == 1 && !memcmp(table, image, n));
    printf("lifetime %zu 65535 1\n", n);

    for (unsigned i = 0; i < FF_ARRAY_ELEMS(calls); i++) {
        int w = calls[i].window, g = calls[i].band, sf = calls[i].scale;
        int cb = calls[i].cb, rtz = calls[i].rtz, offset = calls[i].sample * 16;
        int bits = -177;
        float energy = -177.0f;
        if (calls[i].step) {
            if (calls[i].step == 2)
                s->quantize_band_cost_cache_generation = 65535;
            ff_quantize_band_cost_cache_init(s);
        }
        AACQuantizeBandCostCacheEntry *entry = &s->quantize_band_cost_cache[sf][w * 16 + g];
        /* The uncached quantizer can return before writing bits and energy.
         * On a miss it receives the entry's existing output slots. */
        AACQuantizeBandCostCacheEntry expected = *entry;
        if (calls[i].miss)
            expected.rd = quantize_band_cost(s, data + offset, scaled + offset, 16, sf,
                                             cb, 1.75f, calls[i].limit, &expected.bits, &expected.energy);
        float cost = quantize_band_cost_cached(s, w, g, data + offset, scaled + offset, 16, sf, cb,
                1.75f, calls[i].limit, calls[i].outputs & 1 ? &bits : NULL,
                calls[i].outputs & 2 ? &energy : NULL, rtz);
        VERIFY(av_float2int(cost) == av_float2int(expected.rd));
        VERIFY(av_float2int(entry->rd) == av_float2int(expected.rd));
        VERIFY(entry->bits == expected.bits && av_float2int(entry->energy) == av_float2int(expected.energy));
        VERIFY(bits == (calls[i].outputs & 1 ? expected.bits : -177));
        VERIFY(av_float2int(energy) == av_float2int(calls[i].outputs & 2 ? expected.energy : -177.0f));
        VERIFY(entry->generation == s->quantize_band_cost_cache_generation && entry->cb == cb && entry->rtz == rtz);
        printf("cache %u %u %08x %d %08x\n", i, entry->generation, av_float2int(cost),
               entry->bits, av_float2int(entry->energy));
    }
    av_free(image);
    av_free(scaled);
    av_free(data);
    return 0;
}

static void map_case(SingleChannelElement *sce, int layout)
{
    sce->ics.num_windows = layout == 0 ? 1 : 8;
    sce->ics.num_swb = layout == 0 ? 49 : 16;
    for (int w = 0; w < 8; w++)
        sce->ics.group_len[w] = layout == 2 && (w == 0 || w == 3) ? 3 : 1;
    for (int i = 0; i < 128; i++) {
        sce->zeroes[i] = layout == 3 || (layout != 1 && i % 5 == 0);
        sce->band_type[i] = layout == 1 ? 1 : i % 16;
    }
}

static int bands(void)
{
    SingleChannelElement *sce = av_mallocz(sizeof(*sce));
    uint8_t next[128], after[128];
    VERIFY(sce);
    for (int layout = 0; layout < 4; layout++) {
        map_case(sce, layout);
        uint8_t active[128];
        int count = 0;
        for (int w = 0; w < sce->ics.num_windows; w += sce->ics.group_len[w])
            for (int g = 0; g < sce->ics.num_swb; g++) {
                int b = w * 16 + g;
                if (!sce->zeroes[b] && sce->band_type[b] < RESERVED_BT)
                    active[count++] = b;
            }
        memset(next, 0xc3, sizeof(next));
        ff_init_nextband_map(sce, next);
        printf("map %d ", layout);
        for (int b = 0; b < 128; b++) {
            int successor = b == 0 && count ? active[0] : b;
            for (int i = 0; i + 1 < count; i++)
                if (active[i] == b)
                    successor = active[i + 1];
            VERIFY(next[b] == successor);
            printf("%02x", next[b]);
        }
        putchar('\n');
        /* Every active band can be unlinked. Keep all 127 other entries
         * observable, including at the start and end of the chain. */
        for (int i = 0; i < count; i++) {
            int previous = i ? active[i - 1] : 0, b = active[i];
            memcpy(after, next, sizeof(after));
            ff_nextband_remove(after, previous, b);
            for (int j = 0; j < 128; j++)
                VERIFY(after[j] == (j == previous ? next[b] : next[j]));
        }
        printf("unlinks %d %d\n", layout, count);
    }
    /* Drive the two delta edges independently at both inclusive limits
     * with a successor distinct from the queried band. */
    static const int previous[] = {-100, -1, 0, 59, 160, 255};
    static const int delta[] = {-61, -60, -59, 0, 59, 60, 61};
    next[127] = 3;
    int cases = 0;
    for (unsigned p = 0; p < FF_ARRAY_ELEMS(previous); p++) {
        for (unsigned a = 0; a < FF_ARRAY_ELEMS(delta); a++) {
            for (unsigned b = 0; b < FF_ARRAY_ELEMS(delta); b++) {
                int prior = previous[p], proposed = prior + delta[a], following = proposed + delta[b];
                sce->sf_idx[3] = following;
                int remove = ff_sfdelta_can_remove_band(sce, next, prior, 127);
                int replace = ff_sfdelta_can_replace(sce, next, prior, proposed, 127);
                VERIFY(remove == (prior >= 0 && abs(following - prior) <= SCALE_MAX_DIFF));
                VERIFY(replace == (abs(delta[a]) <= SCALE_MAX_DIFF && abs(delta[b]) <= SCALE_MAX_DIFF));
                cases++;
            }
        }
    }
    printf("delta %d\n", cases);
    av_free(sce);
    return 0;
}

int main(void)
{
#if defined(CONFIG_LIBVIVE_AAC_ENCODER_QUANT_STATE) && CONFIG_LIBVIVE_AAC_ENCODER_QUANT_STATE
    fputs("checked quant-state\n", stderr);
#else
    fputs("stock quant-state\n", stderr);
#endif
    AACEncContext *s = av_mallocz(sizeof(*s));
    VERIFY(s);
    VERIFY(!cache(s));
    av_free(s);
    return bands();
}
