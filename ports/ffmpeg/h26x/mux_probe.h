/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/defs.h"
#include "libavformat/avio.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

int main(void)
{
    uint8_t input[5];
    av_log_set_level(AV_LOG_TRACE);
    while (fread(input, 1, sizeof(input), stdin) == sizeof(input)) {
        int size = AV_RB32(input), mode = input[4], count = -1;
        uint8_t *src = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE), *out = NULL;
        AVIOContext *pb;
        int ret, written;
        if (!src || fread(src, 1, size, stdin) != size)
            return 1;
        if (mode < 6) {
            if (avio_open_dyn_buf(&pb) < 0)
                return 1;
            if (mode < 4)
                ret = mux_record(pb, src, size, mode);
            else
                ret = MUX_SAMPLE(pb, src, size, mode & 1, &count);
            written = avio_close_dyn_buf(pb, &out);
        } else {
            written = size;
            ret = MUX_SAMPLE_BUFFER(src, &out, &written, mode & 1, &count);
        }
        uint8_t header[12];
        AV_WB32(header, ret);
        AV_WB32(header + 4, count);
        AV_WB32(header + 8, written);
        if (fwrite(header, 1, sizeof(header), stdout) != sizeof(header) ||
            (out && fwrite(out, 1, written, stdout) != written))
            return 1;
        av_free(out);
        av_free(src);
    }
    return ferror(stdin) || ferror(stdout);
}
