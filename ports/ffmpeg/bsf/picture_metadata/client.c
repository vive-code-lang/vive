/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

static void released(void *opaque, uint8_t *data)
{
    (*(int *)opaque)++;
}

static const char *status(int ret)
{
    if (!ret)                    return "OK";
    if (ret == AVERROR_INVALIDDATA) return "INVALID";
    if (ret == AVERROR(EINVAL))  return "EINVAL";
    if (ret == AVERROR(ENOMEM))  return "ENOMEM";
    if (ret == AVERROR(ERANGE))  return "ERANGE";
    fprintf(stderr, "unexpected FFmpeg status %d\n", ret);
    abort();
}

static void packet_case(AVBSFContext *ctx, AVPacket *packet, AVPacket *out,
                        char mode, char *hex)
{
    const size_t prefix = 7, size = strcspn(hex, "\r\n") / 2;
    const size_t allocation = prefix + size + AV_INPUT_BUFFER_PADDING_SIZE;
    uint8_t *storage = av_mallocz(allocation), *original = av_malloc(size + 1);
    AVBufferRef *peer = NULL;
    int frees = 0, opaque_frees = 0, ret;
    uint8_t opaque_byte = 42;
    const int readonly = mode == 'r' || mode == 'f';
    for (size_t i = 0; i < size; i++) {
        unsigned value;
        assert(sscanf(hex + 2*i, "%2x", &value) == 1);
        original[i] = storage[prefix + i] = value;
    }
    packet->buf = av_buffer_create(storage, allocation, released, &frees,
                                   readonly ? AV_BUFFER_FLAG_READONLY : 0);
    assert(packet->buf);
    if (mode == 's')
        peer = av_buffer_ref(packet->buf);
    packet->data = storage + prefix;
    packet->size = size;
    packet->pts = -371;
    packet->dts = -405;
    packet->duration = 7;
    packet->pos = 3456;
    packet->time_base = (AVRational){1001, 30000};
    packet->stream_index = 3;
    packet->flags = AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD;
    packet->opaque_ref = av_buffer_create(&opaque_byte, 1, released, &opaque_frees, 0);
    uint8_t *side = av_packet_new_side_data(packet, AV_PKT_DATA_STRINGS_METADATA, 5);
    assert(side && packet->opaque_ref);
    memcpy(side, "k\0xy", 5);
    assert(av_bsf_send_packet(ctx, packet) == 0 && !packet->buf);
    if (mode == 'f')
        av_max_alloc(1);
    ret = av_bsf_receive_packet(ctx, out);
    if (mode == 'f')
        av_max_alloc(INT_MAX);
    printf("%s ", status(ret));
    if (ret == 0) {
        size_t side_len;
        side = av_packet_get_side_data(out, AV_PKT_DATA_STRINGS_METADATA, &side_len);
        assert(out->pts == -371 && out->dts == -405 && out->duration == 7 && out->pos == 3456);
        assert(out->time_base.num == 1001 && out->time_base.den == 30000 && out->stream_index == 3);
        assert(out->flags == (AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD));
        assert(side && side_len == 5 && !memcmp(side, "k\0xy", 5));
        assert(out->opaque_ref && out->opaque_ref->data == &opaque_byte && !opaque_frees);
        if (out->buf->data == storage)
            printf("%td ", out->data - (storage + prefix));
        else
            printf("copy ");
        for (int i = 0; i < out->size; i++)
            printf("%02x", out->data[i]);
    } else {
        assert(!out->data && !out->size && !out->buf && !out->side_data_elems && !out->opaque_ref);
        printf("- -");
    }
    printf(" %d\n", !memcmp(original, storage + prefix, size));
    av_packet_unref(out);
    av_buffer_unref(&peer);
    assert(frees == 1 && opaque_frees == 1);
    av_free(original);
    av_free(storage);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
}

int main(int argc, char **argv)
{
    AVBSFContext *ctx = NULL;
    AVPacket *packet = av_packet_alloc(), *out = av_packet_alloc();
    char *line = NULL;
    size_t capacity = 0;
    assert(argc == 3 && packet && out);
    const AVBitStreamFilter *filter = av_bsf_get_by_name(argv[1]);
    assert(filter && !strcmp(filter->name, argv[1]));
    assert(av_bsf_alloc(filter, &ctx) == 0);
    ctx->par_in->codec_id = !strcmp(argv[1], "prores_metadata") ? AV_CODEC_ID_PRORES :
                            !strcmp(argv[1], "hapqa_extract") ? AV_CODEC_ID_HAP : AV_CODEC_ID_DVVIDEO;
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->time_base_in = (AVRational){1001, 30000};
    int ret = argv[2][0] ? av_set_options_string(ctx->priv_data, argv[2], "=", ":") : 0;
    ret = ret < 0 ? ret : av_bsf_init(ctx);
    printf("init %s\n", status(ret));
    if (ret >= 0) {
        assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
        while (getline(&line, &capacity, stdin) >= 0)
            packet_case(ctx, packet, out, line[0], line + 2);
        assert(av_bsf_send_packet(ctx, NULL) == 0);
        assert(av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
        av_bsf_flush(ctx);
        assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    }
    free(line);
    av_packet_free(&packet);
    av_packet_free(&out);
    av_bsf_free(&ctx);
    return 0;
}
