/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    AVFormatContext *format = NULL;
    AVPacket *packet = av_packet_alloc();
    av_log_set_level(AV_LOG_ERROR);
    if (argc != 2 || !packet || avformat_open_input(&format, argv[1], NULL, NULL) < 0)
        return 1;
    int status;
    while ((status = av_read_frame(format, packet)) >= 0) {
        int64_t fields[] = {packet->pts, packet->dts, packet->duration, packet->pos,
                            packet->stream_index, packet->flags, packet->size};
        if (fwrite(fields, sizeof(fields), 1, stdout) != 1 ||
            fwrite(packet->data, 1, packet->size, stdout) != (size_t)packet->size)
            return 2;
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    avformat_close_input(&format);
    return status == AVERROR_EOF ? 0 : 3;
}
