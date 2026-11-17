/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Inserted after the two original functions by check.py. Each call observes
 * the complete slice context, including cache bytes the function leaves alone.
 */
#include <stdio.h>
#include <stdlib.h>

#define fill_decode_neighbors checked_decode_neighbors
#define fill_decode_caches checked_decode_caches
#include <avc_decode_cache_adapter.h>
#undef fill_decode_caches
#undef fill_decode_neighbors

static unsigned long long edge_checks, cache_checks, field_checks, inter_checks;

static void compare_slice(const H264SliceContext *a, const H264SliceContext *b,
                          int mb_type, const char *phase)
{
    if (!memcmp(a, b, sizeof(*a))) return;
    size_t first = 0;
    while (((const uint8_t *)a)[first] == ((const uint8_t *)b)[first]) first++;
    const char *member = "slice field";
#define IDENTIFY(field) do {                                                        \
        size_t offset = offsetof(H264SliceContext, field);                          \
        if (first >= offset && first < offset + sizeof(a->field)) member = #field; \
    } while (0)
    IDENTIFY(intra4x4_pred_mode_cache); IDENTIFY(non_zero_count_cache);
    IDENTIFY(mv_cache); IDENTIFY(ref_cache); IDENTIFY(mvd_cache); IDENTIFY(direct_cache);
    IDENTIFY(topleft_samples_available); IDENTIFY(top_samples_available);
    IDENTIFY(left_samples_available); IDENTIFY(topright_samples_available);
    IDENTIFY(topleft_mb_xy); IDENTIFY(top_mb_xy); IDENTIFY(topright_mb_xy);
    IDENTIFY(left_mb_xy); IDENTIFY(topleft_type); IDENTIFY(top_type); IDENTIFY(left_type);
    IDENTIFY(topright_type); IDENTIFY(top_cbp); IDENTIFY(left_cbp);
    IDENTIFY(neighbor_transform_size); IDENTIFY(topleft_partition);
#undef IDENTIFY
    fprintf(stderr, "%s %s at MB %d,%d type 0x%x: %s offset %zu is %u/%u\n",
            FF_CACHE_ENTROPY, phase, a->mb_x, a->mb_y, mb_type, member, first,
            ((const uint8_t *)a)[first], ((const uint8_t *)b)[first]);
    abort();
}

static void fill_decode_neighbors(const H264Context *h, H264SliceContext *sl, int kind)
{
    H264SliceContext b;
    memcpy(&b, sl, sizeof(b));
    stock_decode_neighbors(h, sl, kind);
    checked_decode_neighbors(h, &b, kind);
    if (memcmp(b.left_block, sl->left_block, 32)) abort();
    b.left_block = sl->left_block;
    compare_slice(sl, &b, kind, "neighbours");
    edge_checks++;
}

static void fill_decode_caches(const H264Context *h, H264SliceContext *sl, int kind)
{
    H264SliceContext b;
    memcpy(&b, sl, sizeof(b));
    stock_decode_caches(h, sl, kind);
    checked_decode_caches(h, &b, kind);
    compare_slice(sl, &b, kind, "caches");
    cache_checks++;
    field_checks += !!MB_FIELD(sl);
    inter_checks += !!IS_INTER(kind);
}

static void __attribute__((destructor)) report_decode_calls(void)
{
    if (edge_checks || cache_checks)
        fprintf(stderr, "AVC-CACHE %s %llu %llu %llu %llu\n",FF_CACHE_ENTROPY,
                edge_checks,cache_checks,field_checks,inter_checks);
}
