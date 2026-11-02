/* Registered GIF context, input packet and zero- or three-frame AVFrame lifetimes. */
#include "../bench.h"
#include "libavcodec/avcodec.h"

static void check(int success) {
    if (!success)
        exit(45);
}

static void capture_frame(const AVFrame *frame) {
    emit_length(frame->width);
    emit_length(frame->height);
    for (int y = 0; y < frame->height; ++y)
        fwrite(frame->data[0] + (ptrdiff_t)y * frame->linesize[0], 4, frame->width, stdout);
}

int main(int argc, char **argv) {
    if (argc != 5 && argc != 6)
        return 2;
    int encode = !strcmp(argv[1], "encode"), held = atoi(argv[3]), reps = atoi(argv[4]);
    int capture = argc == 6 && !strcmp(argv[5], "--capture");
    const unsigned width = 640, height = 360;
    FILE *input = fopen(argv[2], "rb");
    check(input != NULL);
    unsigned count;
    uint8_t *raw = NULL;
    AVPacket **packets = NULL;
    if (encode) {
        fseek(input, 0, SEEK_END);
        size_t size = ftell(input);
        rewind(input);
        count = size / (width * height);
        raw = malloc(size);
        check(raw && fread(raw, 1, size, input) == size);
    } else {
        char magic[4];
        check(fread(magic, 1, sizeof(magic), input) == sizeof(magic) && !memcmp(magic, "GIFP", 4));
        count = read_u32(input);
        packets = calloc(count, sizeof(*packets));
        for (unsigned i = 0; i < count; ++i) {
            packets[i] = av_packet_alloc();
            unsigned size = read_u32(input);
            check(!av_new_packet(packets[i], size) && fread(packets[i]->data, 1, size, input) == size);
        }
    }
    fclose(input);

    uint64_t frames = 0, pixels = 0, observation = 0, start = nanos();
    for (int rep = 0; rep < reps; ++rep) {
        const AVCodec *codec = encode ? avcodec_find_encoder(AV_CODEC_ID_GIF)
                                      : avcodec_find_decoder(AV_CODEC_ID_GIF);
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        ctx->thread_count = 1;
        if (encode) {
            ctx->width = width;
            ctx->height = height;
            ctx->pix_fmt = AV_PIX_FMT_GRAY8;
            ctx->time_base = (AVRational){1, 12};
        }
        check(!avcodec_open2(ctx, codec, NULL));
        AVFrame *frame = av_frame_alloc(), *loans[3] = {NULL};
        AVPacket *packet = av_packet_alloc();
        for (unsigned i = 0; i < count; ++i) {
            if (encode) {
                frame->width = width;
                frame->height = height;
                frame->format = AV_PIX_FMT_GRAY8;
                frame->pts = i;
                check(!av_frame_get_buffer(frame, 32));
                for (unsigned y = 0; y < height; ++y)
                    memcpy(frame->data[0] + (size_t)y * frame->linesize[0],
                           raw + ((size_t)i * height + y) * width, width);
                check(!avcodec_send_frame(ctx, frame) && !avcodec_receive_packet(ctx, packet));
                observation += packet->size + packet->data[packet->size / 2];
                pixels += (size_t)width * height;
                if (capture) {
                    emit_length(packet->size);
                    fwrite(packet->data, 1, packet->size, stdout);
                }
                av_packet_unref(packet);
            } else {
                check(!avcodec_send_packet(ctx, packets[i]) && !avcodec_receive_frame(ctx, frame));
                pixels += (size_t)frame->width * frame->height;
                observation += frame->data[0][3] +
                    frame->data[0][(size_t)(frame->height / 2) * frame->linesize[0] + (frame->width / 2) * 4];
                if (capture)
                    capture_frame(frame);
                if (held) {
                    av_frame_free(&loans[i % 3]);
                    loans[i % 3] = av_frame_clone(frame);
                    check(loans[i % 3] != NULL);
                }
            }
            ++frames;
            av_frame_unref(frame);
        }
        for (unsigned i = 0; i < 3; ++i) {
            if (capture && loans[i])
                capture_frame(loans[i]);
            av_frame_free(&loans[i]);
        }
        av_frame_free(&frame);
        av_packet_free(&packet);
        avcodec_free_context(&ctx);
    }
    uint64_t elapsed = nanos() - start;
    if (!capture)
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", frames, pixels, observation, elapsed);
    for (unsigned i = 0; packets && i < count; ++i)
        av_packet_free(&packets[i]);
    free(packets);
    free(raw);
    return 0;
}
