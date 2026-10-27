/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Independent reference client of the pinned public libavformat ABI. */
#include <inttypes.h>
#include <stdlib.h>
#include "libavformat/avformat.h"

int main(int argc, char **argv)
{
    if (argc < 4) return 2;
    AVFormatContext *f = NULL;
    AVPacket *p = av_packet_alloc();
    int stream = atoi(argv[2]);
    int ret = avformat_open_input(&f, argv[1], NULL, NULL);
    if (ret >= 0) ret = avformat_find_stream_info(f, NULL);
    for (int i = 3; ret >= 0 && i < argc; ++i) {
        int64_t tick = strtoll(argv[i], NULL, 10);
        ret = av_seek_frame(f, stream, tick, AVSEEK_FLAG_BACKWARD);
        while (ret >= 0) {
            ret = av_read_frame(f, p);
            if (ret < 0) break;
            if (p->stream_index == stream) {
                printf("%"PRId64" %"PRId64" %"PRId64" %"PRId64" %d\n", tick, p->pts, p->dts, p->pos, p->size);
                av_packet_unref(p);
                break;
            }
            av_packet_unref(p);
        }
    }
    if (ret < 0) fprintf(stderr, "avformat seek/read: %s\n", av_err2str(ret));
    av_packet_free(&p);
    avformat_close_input(&f);
    return ret < 0;
}
