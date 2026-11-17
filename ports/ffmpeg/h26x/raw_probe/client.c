/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    const char *names[] = { "h264", "hevc", "vvc", "mpegvideo", "vc1", "h261", "h263", "m4v" };
    enum { count = sizeof(names) / sizeof(names[0]) };
    const FFInputFormat *formats[count];
    for (int i = 0; i < count; i++)
        formats[i] = ffifmt(av_find_input_format(names[i]));
    uint8_t header[4], scores[count];
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned size = AV_RB32(header);
        AVProbeData input = { .filename = "", .buf_size = size,
                              .buf = av_mallocz(size + AVPROBE_PADDING_SIZE) };
        if (!input.buf || fread(input.buf, 1, size, stdin) != size)
            return 1;
        for (int i = 0; i < count; i++)
            scores[i] = formats[i]->read_probe(&input);
        av_free(input.buf);
        if (fwrite(scores, 1, sizeof(scores), stdout) != sizeof(scores))
            return 1;
    }
    return ferror(stdin) != 0;
}
