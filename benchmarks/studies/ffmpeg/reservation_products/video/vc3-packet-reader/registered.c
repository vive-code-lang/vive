#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avformat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct {
    const uint8_t *data;
    int size, pos, chunk;
} Input;

static int pull(void *opaque, uint8_t *dest, int capacity) {
    Input *input = opaque;
    int count = input->size - input->pos;
    if (!count) return AVERROR_EOF;
    if (count > input->chunk) count = input->chunk;
    if (count > capacity) count = capacity;
    memcpy(dest, input->data + input->pos, count);
    input->pos += count;
    return count;
}

static int64_t seek(void *opaque, int64_t offset, int whence) {
    Input *input = opaque;
    if (whence == AVSEEK_SIZE) return input->size;
    whence &= ~AVSEEK_FORCE;
    if (whence == SEEK_CUR) offset += input->pos;
    else if (whence == SEEK_END) offset += input->size;
    else if (whence != SEEK_SET) return AVERROR(EINVAL);
    if (offset < 0 || offset > input->size) return AVERROR(EINVAL);
    input->pos = offset;
    return offset;
}

static int64_t now(clockid_t clock) {
    struct timespec t;
    clock_gettime(clock, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void write_record(FILE *out, const AVPacket *pkt) {
    int64_t fields[] = {pkt->size, pkt->stream_index, pkt->flags, pkt->pts, pkt->dts,
                        pkt->duration, pkt->pos, pkt->time_base.num, pkt->time_base.den};
    fwrite(fields, sizeof(fields), 1, out);
    fwrite(pkt->data, 1, pkt->size, out);
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file || fseek(file, 0, SEEK_END)) return 2;
    int length = ftell(file);
    rewind(file);
    uint8_t *data = malloc(length ? length : 1);
    if (fread(data, 1, length, file) != length) return 2;
    fclose(file);
    int chunk = atoi(argv[2]), seekable = atoi(argv[3]), repeats = atoi(argv[4]);
    FILE *output = strcmp(argv[5], "-") ? fopen(argv[5], "wb") : NULL;
    if (chunk < 1 || repeats < 1) return 2;
    av_log_set_level(AV_LOG_QUIET);
    const AVInputFormat *format = av_find_input_format("dnxhd");
    uint64_t count = 0, bytes = 0, digest = 0;
    int ret = 0;
    int64_t start = now(CLOCK_MONOTONIC), cpu_start = now(CLOCK_PROCESS_CPUTIME_ID);
    for (int i = 0; i < repeats; i++) {
        Input input = {data, length, 0, chunk};
        AVIOContext *io = avio_alloc_context(av_malloc(32768), 32768, 0, &input, pull, NULL, seekable ? seek : NULL);
        AVFormatContext *context = avformat_alloc_context();
        context->pb = io;
        context->flags |= AVFMT_FLAG_CUSTOM_IO;
        ret = avformat_open_input(&context, NULL, format, NULL);
        if (ret == 0) {
            AVPacket *packet = av_packet_alloc();
            while ((ret = av_read_frame(context, packet)) >= 0) {
                count++;
                bytes += packet->size;
                digest += packet->size + (packet->size ? packet->data[0] + packet->data[packet->size - 1] : 0);
                if (output) write_record(output, packet);
                av_packet_unref(packet);
            }
            av_packet_free(&packet);
            avformat_close_input(&context);
        }
        av_freep(&io->buffer);
        avio_context_free(&io);
    }
    int64_t cpu = now(CLOCK_PROCESS_CPUTIME_ID) - cpu_start, wall = now(CLOCK_MONOTONIC) - start;
    if (output) fclose(output);
    printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRId64 " %" PRId64 "\n", ret, count, bytes, digest, wall, cpu);
    free(data);
    return 0;
}
