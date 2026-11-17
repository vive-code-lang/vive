/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/dynamic_hdr_vivid.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    AVDynamicHDRVivid metadata = {0};
    uint8_t header[16];
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        int flags = header[0];
        int logical = (int32_t)AV_RB32(header + 8);
        unsigned physical = AV_RB32(header + 12);
        uint8_t *src = av_malloc(physical + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!src || fread(src, 1, physical, stdin) != physical) return 2;
        memset(src + physical, header[5], AV_INPUT_BUFFER_PADDING_SIZE);
        if (flags & 1) {
            memset(&metadata, header[1], sizeof(metadata));
            metadata.params[0].tm_params[0].three_Spline_num = (int8_t)header[2];
            metadata.params[0].tm_params[1].three_Spline_num = (int8_t)header[3];
            metadata.params[0].color_saturation_num = (int8_t)header[4];
        }
        int ret = ff_parse_itu_t_t35_to_dynamic_hdr_vivid(flags & 2 ? NULL : &metadata,
                                                          flags & 4 ? NULL : src, logical);
        uint8_t result[8];
        AV_WB32(result, ret);
        AV_WB32(result + 4, sizeof(metadata));
        if (fwrite(result, 1, sizeof(result), stdout) != sizeof(result) ||
            fwrite(&metadata, 1, sizeof(metadata), stdout) != sizeof(metadata)) return 2;
        av_free(src);
    }
    return ferror(stdin) || ferror(stdout);
}
