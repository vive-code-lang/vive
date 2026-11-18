/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* ffprobe omits AV_PKT_FLAG_DISPOSABLE from its printed packet flags. */
#include <stdio.h>
#include "libavformat/avformat.h"

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    AVFormatContext *context = NULL;
    AVPacket *packet = av_packet_alloc();
    int result = avformat_open_input(&context, argv[1], NULL, NULL);
    if (result >= 0) result = avformat_find_stream_info(context, NULL);
    while (result >= 0 && (result = av_read_frame(context, packet)) >= 0) {
        printf("%d\n", packet->flags);
        av_packet_unref(packet);
    }
    avformat_close_input(&context);
    av_packet_free(&packet);
    return result == AVERROR_EOF ? 0 : 1;
}
