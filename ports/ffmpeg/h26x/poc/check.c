/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/h264_parse.h"
#include "libavutil/error.h"
#include "avc_poc_adapter.h"
#include <limits.h>
#include <stdio.h>
#include <string.h>

static unsigned rng = 0x41c000;
static unsigned random_word(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

int main(void)
{
    SPS s = { 0 };
    unsigned failures = 0;
    for (int id = 0; id < 256; ++id)
        for (int flags = 0; flags < 64; ++flags) {
            s.profile_idc = id;
            s.constraint_set_flags = flags;
            if (ff_h264_get_profile(&s) != ff_vive_h264_profile(&s))
                return 1;
        }

    for (int i = 0; i < 24000; ++i) {
        s.poc_type = i % 3;
        s.log2_max_frame_num = 4 + random_word() % 13;
        s.log2_max_poc_lsb = 4 + random_word() % 13;
        s.poc_cycle_length = random_word() % 256;
        s.offset_for_top_to_bottom_field = (int)(random_word() % 1024) - 512;
        s.offset_for_non_ref_pic = (int)(random_word() % 1024) - 512;
        for (int j = 0; j < s.poc_cycle_length; j++)
            s.offset_for_ref_frame[j] = (int)(random_word() % 1024) - 512;

        int frame_period = 1 << s.log2_max_frame_num;
        int lsb_period = 1 << s.log2_max_poc_lsb;
        int old_lsb = random_word() % lsb_period;
        int lsb = random_word() % lsb_period;
        if (i % 4 == 0)
            lsb = (old_lsb + lsb_period/2) % lsb_period;
        H264POCContext stock = {
            .frame_num = random_word() % frame_period,
            .prev_frame_num = random_word() % frame_period,
            .prev_frame_num_offset = ((int)(random_word() % 2048) - 6) * frame_period,
            .poc_msb = 12, .prev_poc_lsb = i % 5 == 0 ? -1 : old_lsb,
            .poc_lsb = lsb, .prev_poc_msb = ((int)(random_word() % 16) - 8) * lsb_period,
            .delta_poc_bottom = (int)(random_word() % 8) - 4,
            .delta_poc = { (int)(random_word() % 64) - 32, (int)(random_word() % 8) - 4 },
        };
        /* Deliberately make the type-1 cycle exceed signed POC transport. */
        if (i % 17 == 0 && s.poc_cycle_length)
            s.offset_for_ref_frame[0] = INT_MAX;
        H264POCContext checked = stock;
        int stock_fields[2] = { -117, 421 }, checked_fields[2] = { -117, 421 };
        int stock_picture = 73, checked_picture = 73;
        int structure = 1 + random_word() % 3, ref = random_word() % 4;
        int a = ff_h264_init_poc(stock_fields, &stock_picture, &s, &stock, structure, ref);
        int b = ff_vive_h264_poc(checked_fields, &checked_picture, &s, &checked, structure, ref);
        if (a != b || stock_picture != checked_picture ||
            memcmp(stock_fields, checked_fields, sizeof(stock_fields)) ||
            memcmp(&stock, &checked, sizeof(stock))) {
            fprintf(stderr, "mismatch at case %d mode %d field %d ref %d: status %d/%d, "
                    "fields (%d, %d)/(%d, %d), picture %d/%d\n", i, s.poc_type, structure,
                    ref, a, b, stock_fields[0], stock_fields[1], checked_fields[0],
                    checked_fields[1], stock_picture, checked_picture);
            return 1;
        }
        failures += a < 0;
    }
    printf("24000 POC cases including %u range refusals and 16384 profile cases match stock\n",
           failures);
    return failures == 0;
}
