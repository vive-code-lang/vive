/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the private 8.1.1 entry points using the real decoder structures. */
#include "config.h"
#include "libavutil/internal.h"
#define implicit_weight_table stock_implicit
#define init_scan_tables stock_scans
#include "libavcodec/h264_slice.c"
#undef implicit_weight_table
#undef init_scan_tables
#include "avc_slice_setup_adapter.h"
#include <stdio.h>

static H264Context h, expected;
static H264SliceContext sl;
static H264Picture current, pictures[2][48];
static SPS sps;
static uint32_t seed = 53610;

static uint32_t sample(void)
{
    seed = seed * 1664525U + 1013904223U;
    return seed ^ (seed >> 11);
}

static unsigned test_scans(void)
{
    for (int bypass = 0; bypass < 2; bypass++) {
        sps.transform_bypass = bypass;
        expected = h;
        stock_scans(&expected);
        init_scan_tables(&h);
        if (memcmp(&expected, &h, sizeof(h))) {
            fprintf(stderr, "coefficient scan mismatch, bypass %d\n", bypass);
            exit(1);
        }
    }
    return 2;
}

static int poc(int wide)
{
    uint32_t x = sample();
    return wide ? (int32_t)x : (int)(x % 513) - 256;
}

static unsigned test_implicit(void)
{
    static H264PredWeightTable initial, want;
    for (size_t i = 0; i < sizeof(initial); i++)
        ((uint8_t *)&initial)[i] = sample();
    h.cur_pic_ptr = &current;
    for (int k = 0; k < 3000; k++) {
        int field = k % 3 - 1;
        int wide = k % 7 == 0;
        h.picture_structure = 1 + k / 3 % 3;
        h.mb_aff_frame = !!(k & 2);
        current.poc = poc(wide);
        current.field_poc[0] = poc(wide);
        current.field_poc[1] = poc(wide);
        sl.ref_count[0] = sample() % 16 + 1;
        sl.ref_count[1] = sample() % 16 + 1;
        for (int list = 0; list < 2; list++)
            for (int i = 0; i < 48; i++) {
                sl.ref_list[list][i].parent = &pictures[list][i];
                sl.ref_list[list][i].poc = poc(wide);
                pictures[list][i].long_ref = sample() % 13 == 0;
            }
        if (k % 11 == 0) {
            sl.ref_count[0] = sl.ref_count[1] = 1;
            h.mb_aff_frame = 0;
            field = -1;
            int p = h.picture_structure == PICT_FRAME ? current.poc : current.field_poc[h.picture_structure-1];
            sl.ref_list[0][0].poc = sl.ref_list[1][0].poc = p;
        }
        sl.pwt = initial;
        stock_implicit(&h, &sl, field);
        want = sl.pwt;
        sl.pwt = initial;
        implicit_weight_table(&h, &sl, field);
        if (memcmp(&want, &sl.pwt, sizeof(want))) {
            fprintf(stderr, "implicit weights mismatch, iteration %d field %d\n", k, field);
            exit(1);
        }
    }
    return 3000;
}

int main(void)
{
    h.ps.sps = &sps;
    unsigned scans = test_scans(), weights = test_implicit();
    printf("%u complete scan-table settings and %u implicit weight tables matched\n", scans, weights);
    return 0;
}
