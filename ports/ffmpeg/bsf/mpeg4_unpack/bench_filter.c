/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "libavcodec/bsf.h"
#include "libavcodec/codec_id.h"
#include "libavcodec/defs.h"
#include "libavcodec/packet.h"
#include "libavutil/avutil.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void check(int rc)
{
    if (rc < 0) {
        fprintf(stderr, "%s\n", av_err2str(rc));
        exit(1);
    }
}

static void record(FILE *out, const uint8_t *data, uint32_t size)
{
    if (fwrite(&size, sizeof(size), 1, out) != 1 || (size && fwrite(data, 1, size, out) != size))
        exit(1);
}

static uint64_t now(void)
{
    struct timespec stamp;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &stamp);
    return (uint64_t)stamp.tv_sec * 1000000000 + stamp.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 3 && argc != 4)
        return 2;
    FILE *input = fopen(argv[1], "rb");
    FILE *out = argc == 4 ? fopen(argv[3], "wb") : NULL;
    if (!input || (argc == 4 && !out))
        return 1;
    int repeats = atoi(argv[2]);
    AVBSFContext *ctx = NULL;
    av_log_set_level(AV_LOG_QUIET);
    check(av_bsf_alloc(av_bsf_get_by_name("mpeg4_unpack_bframes"), &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = AV_CODEC_ID_MPEG4;
    ctx->time_base_in = (AVRational){1, 25};
    uint32_t size;
    if (fread(&size, sizeof(size), 1, input) != 1)
        return 1;
    if (size) {
        ctx->par_in->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        ctx->par_in->extradata_size = size;
        if (!ctx->par_in->extradata || fread(ctx->par_in->extradata, 1, size, input) != size)
            return 1;
    }
    check(av_bsf_init(ctx));
    if (out)
        record(out, ctx->par_out->extradata, ctx->par_out->extradata_size);
    AVPacket **originals = NULL;
    size_t count = 0;
    while (fread(&size, sizeof(size), 1, input) == 1) {
        AVPacket *packet = av_packet_alloc();
        check(av_new_packet(packet, size));
        if (fread(packet->data, 1, size, input) != size)
            return 1;
        packet->pts = packet->dts = count;
        packet->duration = 1;
        originals = av_realloc_array(originals, count + 1, sizeof(*originals));
        originals[count++] = packet;
    }
    fclose(input);
    AVPacket *packet = av_packet_alloc();
    uint64_t elapsed, outputs = 0, bytes = 0;
    uint64_t start = now();
    for (int iteration = 0; iteration < repeats; ++iteration) {
        av_bsf_flush(ctx);
        for (size_t i = 0; i <= count; ++i) {
            if (i < count) {
                check(av_packet_ref(packet, originals[i]));
                check(av_bsf_send_packet(ctx, packet));
            } else {
                check(av_bsf_send_packet(ctx, NULL));
            }
            int ret;
            while ((ret = av_bsf_receive_packet(ctx, packet)) == 0) {
                ++outputs;
                bytes += packet->size;
                if (out)
                    record(out, packet->data, packet->size);
                av_packet_unref(packet);
            }
            if (ret != (i < count ? AVERROR(EAGAIN) : AVERROR_EOF))
                check(ret);
        }
    }
    elapsed = now() - start;
    av_packet_free(&packet);
    av_bsf_free(&ctx);
    for (size_t i = 0; i < count; ++i)
        av_packet_free(&originals[i]);
    av_free(originals);
    if (out)
        fclose(out);
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", outputs, bytes, elapsed);
    return 0;
}
