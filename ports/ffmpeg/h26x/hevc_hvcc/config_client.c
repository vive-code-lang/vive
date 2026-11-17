/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/hevc/parse.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    AVCodecContext *c = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_HEVC));
    HEVCParamSets sets = { 0 };
    HEVCSEI sei = { 0 };
    uint8_t header[5];
    if (!c)
        return 1;
    av_log_set_level(AV_LOG_ERROR);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned size = AV_RB32(header), flags = header[4];
        int mode = 99, width = flags >> 3;
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 1;
        if (flags & 2) {
            ff_hevc_ps_uninit(&sets);
            ff_hevc_reset_sei(&sei);
        }
        int result = ff_hevc_decode_extradata(data, size, &sets, &sei, &mode, &width,
                                              flags & 1 ? AV_EF_EXPLODE : 0, !!(flags & 4), c);
        printf("%d %d %d", result, mode, width);
        for (size_t i = 0; i < FF_ARRAY_ELEMS(sets.vps_list); i++)
            if (sets.vps_list[i])
                printf(" V%zu,%d", i, sets.vps_list[i]->nb_layers);
        for (size_t i = 0; i < FF_ARRAY_ELEMS(sets.sps_list); i++)
            if (sets.sps_list[i])
                printf(" S%zu,%d,%d,%d", i, sets.sps_list[i]->width, sets.sps_list[i]->height,
                       sets.sps_list[i]->bit_depth);
        for (size_t i = 0; i < FF_ARRAY_ELEMS(sets.pps_list); i++)
            if (sets.pps_list[i])
                printf(" P%zu,%d", i, sets.pps_list[i]->num_tile_columns);
        printf(" T%d,%d R%d\n", sei.common.alternative_transfer.present,
               sei.common.alternative_transfer.preferred_transfer_characteristics,
               sei.recovery_point.has_recovery_poc);
        av_free(data);
    }
    ff_hevc_ps_uninit(&sets);
    ff_hevc_reset_sei(&sei);
    avcodec_free_context(&c);
    return ferror(stdin) || ferror(stdout);
}
