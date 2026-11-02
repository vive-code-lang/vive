/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <valgrind/callgrind.h>
#include <libavformat/avformat.h>
#include <libavutil/error.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/mem.h>

typedef struct {
    AVRational time_base;
    unsigned count;
    size_t payload_bytes;
    AVPacket **packets;
    uint8_t *remux;
    size_t remux_bytes;
} Oracle;

static void fail(const char *where, int code)
{
    char message[AV_ERROR_MAX_STRING_SIZE];
    av_strerror(code, message, sizeof(message));
    fprintf(stderr, "%s: %s\n", where, message);
    exit(1);
}

static void exact(FILE *file, void *buffer, size_t size)
{
    if (fread(buffer, 1, size, file) != size)
        fail("reading independent packet oracle", AVERROR_INVALIDDATA);
}

static Oracle load_oracle(const char *packet_path, const char *remux_path)
{
    Oracle oracle = {0};
    FILE *file = fopen(packet_path, "rb");
    if (!file)
        fail(packet_path, AVERROR(errno));
    uint8_t header[16];
    exact(file, header, sizeof(header));
    if (memcmp(header, "SCC1", 4))
        fail("oracle format", AVERROR_INVALIDDATA);
    oracle.count = AV_RL32(header + 4);
    oracle.time_base = (AVRational){(int)AV_RL32(header + 8), (int)AV_RL32(header + 12)};
    oracle.packets = av_calloc(oracle.count, sizeof(*oracle.packets));
    if (!oracle.packets)
        fail("packet oracle allocation", AVERROR(ENOMEM));
    for (unsigned i = 0; i < oracle.count; ++i) {
        uint8_t fields[40];
        exact(file, fields, sizeof(fields));
        AVPacket *packet = av_packet_alloc();
        if (!packet || av_new_packet(packet, (int)AV_RL32(fields + 36)) < 0)
            fail("packet oracle allocation", AVERROR(ENOMEM));
        packet->pts = (int64_t)AV_RL64(fields);
        packet->dts = (int64_t)AV_RL64(fields + 8);
        packet->duration = (int64_t)AV_RL64(fields + 16);
        packet->pos = (int64_t)AV_RL64(fields + 24);
        packet->flags = (int)AV_RL32(fields + 32);
        exact(file, packet->data, packet->size);
        oracle.payload_bytes += (size_t)packet->size;
        oracle.packets[i] = packet;
    }
    fclose(file);
    file = fopen(remux_path, "rb");
    if (!file)
        fail(remux_path, AVERROR(errno));
    fseek(file, 0, SEEK_END);
    oracle.remux_bytes = (size_t)ftell(file);
    rewind(file);
    oracle.remux = av_malloc(oracle.remux_bytes);
    if (!oracle.remux)
        fail("remux oracle allocation", AVERROR(ENOMEM));
    exact(file, oracle.remux, oracle.remux_bytes);
    fclose(file);
    return oracle;
}

static void read_lifetime(const char *sample, const Oracle *oracle)
{
    AVFormatContext *context = NULL;
    int code = avformat_open_input(&context, sample, NULL, NULL);
    if (code < 0)
        fail("avformat_open_input", code);
    AVPacket *packet = av_packet_alloc();
    if (!packet)
        fail("av_packet_alloc", AVERROR(ENOMEM));
    unsigned count = 0;
    while ((code = av_read_frame(context, packet)) >= 0) {
        if (count >= oracle->count)
            fail("extra caption packet", AVERROR_INVALIDDATA);
        const AVPacket *expected = oracle->packets[count++];
        if (packet->stream_index != 0 || packet->pts != expected->pts || packet->dts != expected->dts ||
            packet->duration != expected->duration || packet->pos != expected->pos ||
            packet->flags != expected->flags || packet->size != expected->size ||
            memcmp(packet->data, expected->data, packet->size))
            fail("caption packet differs from stock ffprobe", AVERROR_INVALIDDATA);
        av_packet_unref(packet);
    }
    if (code != AVERROR_EOF || count != oracle->count)
        fail("incomplete input lifetime", code == AVERROR_EOF ? AVERROR_INVALIDDATA : code);
    av_packet_free(&packet);
    avformat_close_input(&context);
}

static void write_lifetime(const Oracle *oracle)
{
    AVFormatContext *context = NULL;
    int code = avformat_alloc_output_context2(&context, NULL, "scc", NULL);
    if (code < 0)
        fail("avformat_alloc_output_context2", code);
    AVStream *stream = avformat_new_stream(context, NULL);
    AVPacket *packet = av_packet_alloc();
    if (!stream || !packet)
        fail("output allocation", AVERROR(ENOMEM));
    context->flags |= AVFMT_FLAG_BITEXACT;
    stream->time_base = oracle->time_base;
    stream->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    stream->codecpar->codec_id = AV_CODEC_ID_EIA_608;
    if ((code = avio_open_dyn_buf(&context->pb)) < 0 ||
        (code = avformat_write_header(context, NULL)) < 0)
        fail("opening SCC output", code);
    for (unsigned i = 0; i < oracle->count; ++i) {
        if ((code = av_packet_ref(packet, oracle->packets[i])) < 0)
            fail("av_packet_ref", code);
        packet->stream_index = stream->index;
        av_packet_rescale_ts(packet, oracle->time_base, stream->time_base);
        if ((code = av_write_frame(context, packet)) < 0)
            fail("av_write_frame", code);
        av_packet_unref(packet);
    }
    if ((code = av_write_trailer(context)) < 0)
        fail("av_write_trailer", code);
    uint8_t *data = NULL;
    int size = avio_close_dyn_buf(context->pb, &data);
    context->pb = NULL;
    if (size < 0 || (size_t)size != oracle->remux_bytes || memcmp(data, oracle->remux, size))
        fail("SCC output differs from stock ffmpeg", AVERROR_INVALIDDATA);
    av_free(data);
    av_packet_free(&packet);
    avformat_free_context(context);
}

int main(int argc, char **argv)
{
    if (argc != 6)
        return 2;
    int reading = !strcmp(argv[1], "read");
    if (!reading && strcmp(argv[1], "write"))
        return 2;
    unsigned lifetimes = (unsigned)strtoul(argv[5], NULL, 10);
    Oracle oracle = load_oracle(argv[3], argv[4]);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    for (unsigned i = 0; i < lifetimes; ++i) {
        if (reading)
            read_lifetime(argv[2], &oracle);
        else
            write_lifetime(&oracle);
    }
    CALLGRIND_DUMP_STATS_AT("SCC lifetime region");
    CALLGRIND_STOP_INSTRUMENTATION;
    printf("{\"job\":\"%s\",\"lifetimes\":%u,\"packet_count\":%u,\"payload_bytes\":%zu,\"output_bytes\":%zu}\n",
           argv[1], lifetimes, oracle.count * lifetimes, oracle.payload_bytes * lifetimes,
           (reading ? 0 : oracle.remux_bytes) * lifetimes);
    for (unsigned i = 0; i < oracle.count; ++i)
        av_packet_free(&oracle.packets[i]);
    av_free(oracle.packets);
    av_free(oracle.remux);
    return 0;
}
