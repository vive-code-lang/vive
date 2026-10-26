/* One untimed corpus pass, then repeated in-process AVCodec send/receive calls. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/error.h>

static void fail(const char *why) {
    fprintf(stderr, "%s\n", why);
    exit(1);
}

static void checked(int status, const char *operation) {
    if (status < 0) {
        char error[AV_ERROR_MAX_STRING_SIZE];
        av_strerror(status, error, sizeof error);
        fprintf(stderr, "%s: %s\n", operation, error);
        exit(1);
    }
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime failed");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

struct run {
    AVCodecContext *context;
    AVFrame **frames, *frame;
    AVPacket **packets, *packet;
    int encode, packet_samples, count;
};

static void prepare(struct run *r, const char *codec_name, const char *corpus) {
    const AVCodec *codec = r->encode ? avcodec_find_encoder_by_name(codec_name)
                                     : avcodec_find_decoder_by_name(codec_name);
    if (!codec) fail("requested G.711 codec is unavailable");
    r->context = avcodec_alloc_context3(codec);
    r->frame = av_frame_alloc();
    r->packet = av_packet_alloc();
    if (!r->context || !r->frame || !r->packet) fail("allocation failed");
    av_channel_layout_default(&r->context->ch_layout, 1);
    r->context->sample_fmt = AV_SAMPLE_FMT_S16;
    r->context->sample_rate = 8000;
    r->context->time_base = (AVRational){1, 8000};
    r->context->thread_count = 1;
    checked(avcodec_open2(r->context, codec, NULL), "open codec");

    FILE *src = fopen(corpus, "rb");
    if (!src || fseek(src, 0, SEEK_END)) fail("cannot open corpus");
    long size = ftell(src);
    rewind(src);
    int width = r->encode ? 2 : 1;
    int bytes = width * r->packet_samples;
    if (size <= 0 || size % bytes || size / bytes > INT_MAX) fail("partial or oversized corpus");
    r->count = (int)(size / bytes);
    if (r->encode) r->frames = calloc(r->count, sizeof *r->frames);
    else r->packets = calloc(r->count, sizeof *r->packets);
    if (!r->frames && !r->packets) fail("allocation failed");
    for (int i = 0; i < r->count; ++i) {
        uint8_t *data;
        if (r->encode) {
            AVFrame *frame = r->frames[i] = av_frame_alloc();
            if (!frame) fail("frame allocation failed");
            frame->format = r->context->sample_fmt;
            frame->sample_rate = r->context->sample_rate;
            frame->nb_samples = r->packet_samples;
            checked(av_channel_layout_copy(&frame->ch_layout, &r->context->ch_layout), "set layout");
            checked(av_frame_get_buffer(frame, 0), "allocate frame samples");
            data = frame->data[0];
        } else {
            AVPacket *packet = r->packets[i] = av_packet_alloc();
            if (!packet) fail("packet allocation failed");
            checked(av_new_packet(packet, bytes), "allocate packet bytes");
            data = packet->data;
        }
        if (fread(data, 1, bytes, src) != (size_t)bytes) fail("short corpus read");
    }
    fclose(src);
}

static uint64_t pass(struct run *r, FILE *out) {
    uint64_t samples = 0;
    for (int i = 0; i < r->count; ++i) {
        const uint8_t *data;
        int n, bytes;
        if (r->encode) {
            checked(avcodec_send_frame(r->context, r->frames[i]), "send frame");
            checked(avcodec_receive_packet(r->context, r->packet), "receive packet");
            n = bytes = r->packet->size; /* mono G.711 has one byte per sample */
            data = r->packet->data;
        } else {
            checked(avcodec_send_packet(r->context, r->packets[i]), "send packet");
            checked(avcodec_receive_frame(r->context, r->frame), "receive frame");
            if (r->frame->format != AV_SAMPLE_FMT_S16 || r->frame->ch_layout.nb_channels != 1)
                fail("decoded format differs");
            n = r->frame->nb_samples;
            bytes = n * 2;
            data = r->frame->data[0];
        }
        if (n != r->packet_samples) fail("output sample count differs");
        if (out && fwrite(data, 1, bytes, out) != (size_t)bytes) fail("short verification write");
        samples += (unsigned)n;
    }
    return samples;
}

int main(int argc, char **argv) {
    if (argc != 6 && argc != 7) fail("usage: codec_bench encode|decode pcm_alaw|pcm_mulaw packet_samples cycles corpus [output]");
    struct run r = {0};
    r.encode = strcmp(argv[1], "encode") == 0;
    if (!r.encode && strcmp(argv[1], "decode")) fail("unknown direction");
    r.packet_samples = atoi(argv[3]);
    int cycles = atoi(argv[4]);
    if (r.packet_samples < 1 || r.packet_samples > INT_MAX/2 || cycles < 0) fail("invalid size");
    prepare(&r, argv[2], argv[5]);
    FILE *out = argc == 7 ? fopen(argv[6], "wb") : NULL;
    if (argc == 7 && !out) fail("cannot open output");
    pass(&r, out);
    if (out && fclose(out)) fail("cannot close output");
    uint64_t start = now(), samples = 0;
    for (int i = 0; i < cycles; ++i) samples += pass(&r, NULL);
    uint64_t elapsed = now() - start;
    int status;
    if (r.encode) {
        checked(avcodec_send_frame(r.context, NULL), "flush encoder");
        status = avcodec_receive_packet(r.context, r.packet);
    } else {
        checked(avcodec_send_packet(r.context, NULL), "flush decoder");
        status = avcodec_receive_frame(r.context, r.frame);
    }
    if (status != AVERROR_EOF) fail("unexpected output after final packet");
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", elapsed, (uint64_t)r.count * cycles, samples);
    for (int i = 0; i < r.count; ++i) {
        if (r.encode) av_frame_free(&r.frames[i]); else av_packet_free(&r.packets[i]);
    }
    free(r.frames);
    free(r.packets);
    av_frame_free(&r.frame);
    av_packet_free(&r.packet);
    avcodec_free_context(&r.context);
    return 0;
}
