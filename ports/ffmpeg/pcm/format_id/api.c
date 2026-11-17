/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/internal.h"
#include "libavutil/intreadwrite.h"

typedef struct PCMCase {
    int depth, floating, big, signs;
} PCMCase;

static enum AVCodecID lookup(PCMCase p)
{
    return ff_get_pcm_codec_id(p.depth, p.floating, p.big, p.signs);
}

static int grid(void)
{
    const int controls[] = { 0, 1, 2, -1 };
    const int extra_masks[] = { -1, ~1, 0xffff, INT_MIN };
    for (int width = -6; width <= 68; width++) {
        int depth = width == -6 ? INT_MIN : width == -5 ? INT_MAX : width;
        for (size_t f = 0; f < 4; f++)
            for (size_t b = 0; b < 4; b++)
                for (int m = 0; m < 260; m++) {
                    PCMCase p = { depth, controls[f], controls[b],
                                  m < 256 ? m : extra_masks[m - 256] };
                    uint8_t bytes[4];
                    AV_WL32(bytes, lookup(p));
                    if (fwrite(bytes, sizeof(bytes), 1, stdout) != 1)
                        return 1;
                }
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 1)
        return grid();
    if (argc != 5)
        return 2;
    const PCMCase p = { atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]) };
    puts(avcodec_get_name(lookup(p)));
    return 0;
}
