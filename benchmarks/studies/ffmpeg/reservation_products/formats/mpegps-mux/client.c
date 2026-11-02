/* Count the public mux operation on packets from the two original NUT films. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

int main(int argc, char **argv)
{
    AVFormatContext *in = NULL, *out = NULL;
    AVPacket **movie = NULL, *packet = av_packet_alloc();
    int n = 0, ret, limit, bytes;
    uint8_t *wire;
    if (argc != 4 || !packet)
        return 2;
    limit = atoi(argv[3]);
    if (avformat_open_input(&in, argv[1], NULL, NULL) < 0 ||
        avformat_find_stream_info(in, NULL) < 0 ||
        avformat_alloc_output_context2(&out, NULL, argv[2], NULL) < 0)
        return 3;
    for (unsigned i = 0; i < in->nb_streams; ++i) {
        AVStream *st = avformat_new_stream(out, NULL);
        if (!st || avcodec_parameters_copy(st->codecpar, in->streams[i]->codecpar) < 0)
            return 4;
    }
    if (avio_open_dyn_buf(&out->pb) < 0 || avformat_write_header(out, NULL) < 0)
        return 5;
    while (n < limit && (ret = av_read_frame(in, packet)) == 0) {
        if (av_reallocp_array(&movie, n + 1, sizeof(*movie)) < 0)
            return 6;
        movie[n++] = av_packet_clone(packet);
        if (!movie[n - 1])
            return 6;
        av_packet_unref(packet);
    }
    if (n != limit)
        return 7;
    CALLGRIND_TOGGLE_COLLECT;
    for (int i = 0; i < n; ++i) {
            if (av_packet_ref(packet, movie[i]) < 0)
                return 8;
            int index = packet->stream_index;
            av_packet_rescale_ts(packet, in->streams[index]->time_base, out->streams[index]->time_base);
            if (av_interleaved_write_frame(out, packet) < 0)
                return 9;
    }
    if (av_write_trailer(out) < 0)
        return 10;
    CALLGRIND_TOGGLE_COLLECT;
    bytes = avio_close_dyn_buf(out->pb, &wire);
    out->pb = NULL;
    if (bytes <= 0 || fwrite(wire, 1, bytes, stdout) != (size_t)bytes)
        return 11;
    av_free(wire);
    for (int i = 0; i < n; ++i) av_packet_free(&movie[i]);
    av_free(movie);
    av_packet_free(&packet);
    avformat_free_context(out);
    avformat_close_input(&in);
    fprintf(stderr, "packets=%d bytes=%d\n", n, bytes);
    return 0;
}
