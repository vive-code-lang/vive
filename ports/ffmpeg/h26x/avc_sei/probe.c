/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavcodec/h264_ps.h"
#include "libavcodec/h264_sei.h"

static void state(const void *ptr, size_t size)
{
    const uint8_t *p = ptr;
    while (size--)
        printf("%02x", *p++);
}

int main(void)
{
    H264SEIContext sei = { 0 };
    H264ParamSets ps = { 0 };
    SPS sps = { 0 };
    uint8_t head[8];
    av_log_set_level(AV_LOG_QUIET);
    for (int cancel = -1; cancel <= 2; cancel++)
        for (int type = 0; type <= 8; type++)
            for (int interpretation = 0; interpretation <= 3; interpretation++) {
                H2645SEIFramePacking h = { .arrangement_cancel_flag = cancel, .arrangement_type = type,
                                           .content_interpretation_type = interpretation };
                const char *mode = ff_h264_sei_stereo_mode(&h);
                puts(mode ? mode : "(null)");
            }
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        int scenario = head[1], size = AV_RB32(head + 4);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        GetBitContext gb;
        if (!data || fread(data, 1, size, stdin) != size)
            return 1;
        if (head[0])
            ff_h264_sei_uninit(&sei);
        sps.nal_hrd_parameters_present_flag = scenario & 1;
        sps.vcl_hrd_parameters_present_flag = !!(scenario & 2);
        sps.pic_struct_present_flag = !!(scenario & 4);
        sps.cpb_cnt = 3;
        sps.initial_cpb_removal_delay_length = scenario & 8 ? 31 : 5;
        sps.cpb_removal_delay_length = scenario & 8 ? 32 : 4;
        sps.dpb_output_delay_length = scenario & 8 ? 32 : 4;
        sps.time_offset_length = scenario & 8 ? 31 : 5;
        ps.sps_list[0] = scenario & 16 ? NULL : &sps;
        if (init_get_bits(&gb, data, size * 8 - head[3]) < 0)
            return 2;
        skip_bits_long(&gb, head[2] * 8);
        int ret = ff_h264_sei_decode(&sei, &gb, &ps, NULL);
        int timing = sei.picture_timing.present ?
                ff_h264_sei_process_picture_timing(&sei.picture_timing, &sps, NULL) : 0;
        printf("%d %d %d %d %d %d ", ret, timing, get_bits_count(&gb),
               sei.recovery_point.recovery_frame_cnt, sei.common.frame_packing.present, sei.common.afd.present);
        state(&sei.picture_timing, sizeof(sei.picture_timing));
        state(&sei.buffering_period, sizeof(sei.buffering_period));
        state(&sei.green_metadata, sizeof(sei.green_metadata));
        putchar('\n');
        av_free(data);
    }
    ff_h264_sei_uninit(&sei);
    return ferror(stdin);
}
