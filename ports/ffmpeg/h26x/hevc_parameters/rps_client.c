/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/hevc/ps.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

/* Compare the reader cursor and every public RPS member, including the
 * fields and unused displacement slots left untouched on a partial refusal. */
int main(void)
{
    HEVCSPS *sps = av_mallocz(sizeof(*sps));
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    uint8_t header[4];
    if (!ctx || !sps)
        return 1;
    av_log_set_level(AV_LOG_QUIET);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        uint8_t data[1024 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        const unsigned mode = header[0], count = header[1], bits = AV_RB16(header + 2);
        ShortTermRPS local, *rps = mode == 2 ? &local : &sps->st_rps[mode];
        GetBitContext gb;
        uint32_t result[42];
        if (count > 31 || bits > 8192 || fread(data, 1, (bits + 7) / 8, stdin) != (bits + 7) / 8)
            return 2;
        sps->nb_st_rps = 3;
        for (unsigned i = 0; i <= sps->nb_st_rps; i++) {
            sps->st_rps[i].num_delta_pocs = count;
            for (unsigned j = 0; j < count; j++) {
                int displacement = (j + 1) * (i + 1);
                sps->st_rps[i].delta_poc[j] = j & 1 ? displacement : -displacement;
            }
        }
        memset(rps, 0xa6, sizeof(*rps));
        if (init_get_bits(&gb, data, bits) < 0)
            return 3;
        result[0] = ff_hevc_decode_short_term_rps(&gb, ctx, rps, sps, mode == 2);
        result[1] = get_bits_count(&gb);
        memcpy(&result[2], rps->delta_poc, sizeof(rps->delta_poc));
        result[34] = rps->used;
        result[35] = rps->delta_idx;
        result[36] = rps->num_negative_pics;
        result[37] = rps->num_delta_pocs;
        result[38] = rps->rps_idx_num_delta_pocs;
        result[39] = rps->abs_delta_rps;
        result[40] = rps->delta_rps_sign;
        result[41] = rps->rps_predict | rps->use_delta << 1;
        if (fwrite(result, sizeof(result), 1, stdout) != 1)
            return 4;
    }
    avcodec_free_context(&ctx);
    av_free(sps);
    return ferror(stdin) || fflush(stdout) != 0;
}
