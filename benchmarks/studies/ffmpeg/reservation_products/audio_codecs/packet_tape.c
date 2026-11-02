/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdint.h>
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    AVFormatContext *input = NULL;
    if (avformat_open_input(&input, argv[1], NULL, NULL) < 0 ||
        avformat_find_stream_info(input, NULL) < 0) return 3;
    int stream = av_find_best_stream(input, AVMEDIA_TYPE_AUDIO, -1, -1, NULL, 0);
    if (stream < 0) return 4;
    FILE *output = fopen(argv[2], "wb");
    AVPacket *packet = av_packet_alloc();
    if (!output || !packet) return 5;
    int status;
    while ((status = av_read_frame(input, packet)) >= 0) {
        if (packet->stream_index == stream) {
            uint8_t header[4];
            AV_WB32(header, packet->size);
            if (fwrite(header, 1, sizeof(header), output) != sizeof(header) ||
                fwrite(packet->data, 1, packet->size, output) != (size_t)packet->size) return 6;
        }
        av_packet_unref(packet);
    }
    av_packet_free(&packet);
    avformat_close_input(&input);
    return status != AVERROR_EOF || fclose(output);
}
