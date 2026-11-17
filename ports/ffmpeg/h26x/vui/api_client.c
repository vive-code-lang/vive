/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include "libavcodec/defs.h"
#include "libavcodec/h2645_vui.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void capture(void *ctx, int level, const char *format, va_list args)
{
    printf("log %d ", level);
    vprintf(format, args);
}

#define VALUE(i) ((int32_t)(seed + UINT32_C(0x9e3779b9) * (i)))

int main(void)
{
    uint8_t header[12];
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(capture);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned bits = AV_RB32(header), skip = AV_RB32(header + 4), seed = AV_RB32(header + 8);
        size_t size = (bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
        uint8_t *data = av_malloc(size);
        if (!data || fread(data, 1, size, stdin) != size)
            return 2;
        H2645VUI v = {
            .sar = {VALUE(0), VALUE(1)}, .aspect_ratio_idc = VALUE(2),
            .aspect_ratio_info_present_flag = VALUE(3), .overscan_info_present_flag = VALUE(4),
            .overscan_appropriate_flag = VALUE(5), .video_signal_type_present_flag = VALUE(6),
            .video_format = VALUE(7), .video_full_range_flag = VALUE(8),
            .colour_description_present_flag = VALUE(9), .colour_primaries = VALUE(10),
            .transfer_characteristics = VALUE(11), .matrix_coeffs = VALUE(12),
            .chroma_loc_info_present_flag = VALUE(13), .chroma_sample_loc_type_top_field = VALUE(14),
            .chroma_sample_loc_type_bottom_field = VALUE(15), .chroma_location = VALUE(16),
        };
        GetBitContext gb;
        if (init_get_bits(&gb, data, bits) < 0)
            return 3;
        skip_bits_long(&gb, skip);
        ff_h2645_decode_common_vui_params(&gb, &v, NULL);
        int32_t state[] = {v.sar.num, v.sar.den, v.aspect_ratio_idc, v.aspect_ratio_info_present_flag,
            v.overscan_info_present_flag, v.overscan_appropriate_flag, v.video_signal_type_present_flag,
            v.video_format, v.video_full_range_flag, v.colour_description_present_flag,
            v.colour_primaries, v.transfer_characteristics, v.matrix_coeffs, v.chroma_loc_info_present_flag,
            v.chroma_sample_loc_type_top_field, v.chroma_sample_loc_type_bottom_field, v.chroma_location};
        printf("%d", get_bits_count(&gb));
        for (size_t i = 0; i < sizeof(state)/sizeof(*state); i++)
            printf(" %d", (int)state[i]);
        putchar('\n');
        av_free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
