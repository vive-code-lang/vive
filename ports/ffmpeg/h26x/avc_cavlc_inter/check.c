/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#define ff_h264_pred_direct_motion test_cavlc_direct
#include "libavcodec/h264_cavlc.c"
#include "avc_cavlc_inter_adapter.h"
#include <stdio.h>

/* Both callers use this fixture for the shared direct-prediction service.
 * It changes the subpartition cache just as a direct prediction can, making a
 * stale read observable. The registered corpus uses the real decoder service. */
void test_cavlc_direct(const H264Context *h, H264SliceContext *sl, int *mode)
{
    *mode |= MB_TYPE_16x16;
    for (int part = 0; part < 4; part++) {
        if (IS_DIRECT(sl->sub_mb_type[part]))
            sl->sub_mb_type[part] |= MB_TYPE_16x16;
        for (int list = 0; list < 2; list++) {
            sl->ref_cache[list][scan8[4 * part] + 1] = 2 + part;
            sl->mv_cache[list][scan8[4 * part]][0] = -19 + part;
        }
    }
}

#include "pinned_inter_reference.h"

static unsigned rng = 0xa67d;
static unsigned random_value(unsigned count)
{
    rng = 1664525 * rng + 1013904223;
    return (rng >> 8) % count;
}

static void bit(uint8_t *data, int *pos, unsigned value)
{
    data[*pos >> 3] |= (value & 1) << (7 - (*pos & 7));
    ++*pos;
}

static void ue(uint8_t *data, int *pos, unsigned value)
{
    unsigned n = value + 1, zeros = 0;
    for (unsigned z = n; z >>= 1; ) ++zeros;
    for (unsigned i = 0; i < zeros; ++i) bit(data, pos, 0);
    for (int i = zeros; i >= 0; --i) bit(data, pos, n >> i);
}

static void reference_code(uint8_t *data, int *pos, unsigned count, int bad)
{
    if (count == 1) return;
    if (count == 2) bit(data, pos, random_value(2));
    else ue(data, pos, bad || !count ? count : random_value(count));
}

int main(void)
{
    static H264Context h;
    static H264SliceContext stock, checked;
    static SPS sps;
    h.ps.sps = &sps;
    av_log_set_level(AV_LOG_QUIET);
    unsigned refusals = 0, subparts = 0, direct = 0;
    for (unsigned t = 0; t < 8192; ++t) {
        uint8_t data[2048] = {0};
        int prefix = t % 8, pos = prefix, b_slice = !!(t & 8), flags[4] = {0};
        const PMbInfo *shape = b_slice ? &ff_h264_b_mb_type_info[random_value(23)] :
                                       &ff_h264_p_mb_type_info[random_value(5)];
        unsigned int original = shape->type, changed = original;
        const int parts = shape->partition_count;
        int a = t & 1, b = a;
        sps.direct_8x8_inference_flag = !!(t & 2);
        stock.list_count = b_slice ? 2 : 1;
        stock.slice_type_nos = b_slice ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
        stock.mb_mbaff = !!(t & 4);
        for (int l = 0; l < 2; l++) {
            stock.ref_count[l] = t % 37 == 0 ? 0 : 1 + random_value(4);
            for (int i = 0; i < sizeof(stock.ref_cache[l]); i++) {
                stock.ref_cache[l][i] = (int)random_value(7) - 2;
                stock.mv_cache[l][i][0] = random_value(65536);
                stock.mv_cache[l][i][1] = random_value(65536);
            }
        }
        memset(stock.mvd_cache, 0x91, sizeof(stock.mvd_cache));
        memset(stock.direct_cache, 0x72, sizeof(stock.direct_cache));
        memset(stock.sub_mb_type, 0x19, sizeof(stock.sub_mb_type));
        if (parts == 4) {
            for (int i = 0; i < 4; i++) {
                unsigned limit = b_slice ? 13 : 4, code = random_value(limit);
                flags[i] = b_slice ? ff_h264_b_sub_mb_type_info[code].type :
                                     ff_h264_p_sub_mb_type_info[code].type;
                if (t % 11 == 0 && i == (int)(t%4)) code = limit;
                ue(data, &pos, code);
            }
            for (int l = 0; l < stock.list_count; l++)
                for (int i = 0; i < 4; i++)
                    if (!IS_DIRECT(flags[i]) && IS_DIR(flags[i],0,l))
                        reference_code(data, &pos, IS_REF0(original) ? 1 : stock.ref_count[l] << stock.mb_mbaff,
                                       t % 23 == 0 && i == (int)(t%4));
            ++subparts;
        } else if (!IS_DIRECT(original)) {
            for (int l = 0; l < stock.list_count; l++)
                for (int i = 0; i < parts; i++)
                    if (IS_DIR(original,i,l))
                        reference_code(data, &pos, stock.ref_count[l] << stock.mb_mbaff, t % 23 == 0);
        } else {
            ++direct;
        }
        for (int j = 0; j < 64; j++) ue(data, &pos, random_value(39));
        int declared = pos;
        if (t % 13 == 0) {
            declared = prefix + random_value(pos - prefix);
            memset(data + (declared + 7)/8, 0, sizeof(data) - (declared + 7)/8);
        }
        init_get_bits(&stock.gb, data, declared);
        skip_bits_long(&stock.gb, prefix);
        checked = stock;
        int old = stock_inter(&h,&stock,parts,&original,&a);
        int cur = ff_vive_cavlc_inter(&h,&checked,parts,&changed,&b);
        if (old != cur || (!old && (a != b || original != changed)) ||
            get_bits_count(&stock.gb) != get_bits_count(&checked.gb) ||
            memcmp(stock.sub_mb_type, checked.sub_mb_type, sizeof(stock.sub_mb_type)) ||
            memcmp(stock.ref_cache, checked.ref_cache, sizeof(stock.ref_cache)) ||
            memcmp(stock.mv_cache, checked.mv_cache, sizeof(stock.mv_cache)) ||
            memcmp(stock.mvd_cache, checked.mvd_cache, sizeof(stock.mvd_cache)) ||
            memcmp(stock.direct_cache, checked.direct_cache, sizeof(stock.direct_cache))) {
            fprintf(stderr, "case %u, mode %#x partitions %d; rc %d/%d bits %d/%d allowed %d/%d\n",
                    t,shape->type,parts,old,cur,get_bits_count(&stock.gb),get_bits_count(&checked.gb),a,b);
            return 1;
        }
        refusals += old != 0;
    }
    printf("8192 independent CAVLC inter cache/cursor comparisons: %u four-part, %u direct, %u refused\n",
           subparts,direct,refusals);
    return !(refusals && subparts && direct);
}
