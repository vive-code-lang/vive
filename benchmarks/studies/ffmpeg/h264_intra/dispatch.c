/* Observe the actual initialized function tables in each linked AVCodec client. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/codec_id.h"
#include "libavcodec/h264pred.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"

int main(int argc, char **argv)
{
    static const int depths[] = {8, 9, 10, 12, 14};
    if (argc == 2)
        av_force_cpu_flags(0);
    for (unsigned d = 0; d < FF_ARRAY_ELEMS(depths); ++d) {
        for (int chroma = 1; chroma <= 3; ++chroma) {
            H264PredContext context = {0};
            ff_h264_pred_init(&context, AV_CODEC_ID_H264, depths[d], chroma);
#define OBSERVE(table)                                                              \
            for (unsigned i = 0; i < FF_ARRAY_ELEMS(context.table); ++i)            \
                if (context.table[i])                                               \
                    printf("%d %d %s %u %" PRIdPTR "\n", depths[d], chroma, #table, i, \
                           (intptr_t)context.table[i] - (intptr_t)ff_h264_pred_init);
            OBSERVE(pred16x16)
            OBSERVE(pred4x4)
            OBSERVE(pred8x8)
            OBSERVE(pred8x8l)
            OBSERVE(pred4x4_add)
            OBSERVE(pred8x8l_add)
            OBSERVE(pred8x8l_filter_add)
            OBSERVE(pred8x8_add)
            OBSERVE(pred16x16_add)
#undef OBSERVE
        }
    }
    return 0;
}
