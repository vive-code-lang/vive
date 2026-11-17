/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vp3dsp.h"
#include "libavcodec/vp56data.h"
#include "libavutil/intreadwrite.h"
#include "vp56_vive.h"

enum { FILTER_WORDS = 256, MAX_TAIL = 4, SENTINEL = 0x5a5a5a5a };
typedef struct { uint32_t packed; unsigned lanes; } Tail;
static const Tail layouts[] = {{0x00020002, 4}, {0x02020202, 2}};

/* The pinned DSP writes a packed tail after its 256 scalar entries. */
static int native_tail(const int *table, int limit, Tail layout)
{
    for (unsigned i = 0; i < layout.lanes; ++i)
        if ((uint32_t)table[FILTER_WORDS + i] != layout.packed * limit)
            return 0;
    for (unsigned i = layout.lanes; i <= MAX_TAIL; ++i)
        if (table[FILTER_WORDS + i] != SENTINEL) return 0;
    return 1;
}

static int compare(unsigned q, const int *reference, Tail layout, int big)
{
    uint8_t storage[(1 + FILTER_WORDS + MAX_TAIL + 1) * 4], before[sizeof(storage)];
    uint8_t *table = storage + 4;
    size_t words = FILTER_WORDS + layout.lanes, bytes = words * 4;
    memset(storage, 0x5a, sizeof(storage));
    memcpy(before, storage, sizeof(storage));
    for (int changed = 0; changed <= 1; ++changed) {
        unsigned previous = changed ? (q + 1) % 64 : q;
        uint64_t dc = UINT64_MAX, ac = UINT64_MAX;
        if (!vive_vp56_dequant(q, previous, table, bytes, layout.packed, layout.lanes, big, &dc, &ac) ||
            dc != 4u * ff_vp56_dc_dequant[q] || ac != 4u * ff_vp56_ac_dequant[q])
            return 0;
        if (!changed && memcmp(storage, before, sizeof(storage)))
            return 0;
    }
    for (size_t i = 0; i < words; ++i) {
        uint32_t actual = big ? AV_RB32(table + i * 4) : AV_RL32(table + i * 4);
        uint32_t expected = i < FILTER_WORDS ? (uint32_t)reference[i]
                                              : layout.packed * ff_vp56_filter_threshold[q];
        if (actual != expected) return 0;
    }
    return !memcmp(storage, before, 4) &&
           !memcmp(table + bytes, before + 4 + bytes, sizeof(storage) - 4 - bytes);
}

int main(void)
{
    unsigned native_lanes = 0;
    for (unsigned q = 0; q < 64; ++q) {
        int storage[1 + FILTER_WORDS + MAX_TAIL + 1], *reference = storage + 1;
        memset(storage, 0x5a, sizeof(storage));
        ff_vp3dsp_set_bounding_values(reference, ff_vp56_filter_threshold[q]);
        int matched = 0;
        for (size_t i = 0; i < sizeof(layouts) / sizeof(*layouts); ++i) {
            Tail layout = layouts[i];
            if (native_tail(reference, ff_vp56_filter_threshold[q], layout)) {
                ++matched;
                native_lanes = layout.lanes;
            }
            for (int big = 0; big <= 1; ++big)
                if (!compare(q, reference, layout, big)) {
                    fprintf(stderr, "dequant mismatch q=%u lanes=%u big=%d\n", q, layout.lanes, big);
                    return 1;
                }
        }
        if (matched != 1 || storage[0] != SENTINEL) {
            fprintf(stderr, "unexpected native DSP tail q=%u\n", q);
            return 1;
        }
    }
    printf("64 quantizers, 256 rebuilt tables and 256 unchanged tables matched (native tail %u words)\n",
           native_lanes);
    return 0;
}
