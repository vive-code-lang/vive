/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavcodec/codec_desc.h"
#include "libavutil/opt.h"
#include "libavutil/mem.h"

#define CHECK(e) do { if (!(e)) { fprintf(stderr, "%s:%d: %s\n", name, __LINE__, #e); exit(1); } } while (0)

static void hex(const uint8_t *data, size_t n)
{
    if (!n)
        putchar('-');
    for (size_t i = 0; i < n; i++)
        printf("%02x", data[i]);
}

static const char *status(int ret)
{
    if (!ret) return "ok";
    if (ret == AVERROR_INVALIDDATA) return "invalid";
    if (ret == AVERROR_PATCHWELCOME) return "unsupported";
    if (ret == AVERROR(ENOMEM)) return "oom";
    return "unexpected";
}

static unsigned nibble(char c)
{
    return c <= '9' ? c - '0' : c - 'a' + 10;
}

static void run(const char *name, const char *filter, const char *codec,
                int option, int key, int limit, int prior, const char *payload)
{
    const AVCodecDescriptor *descriptor = avcodec_descriptor_get_by_name(codec);
    const AVBitStreamFilter *bsf = av_bsf_get_by_name(filter);
    AVBSFContext *ctx = NULL;
    AVPacket *in = av_packet_alloc(), *kept = av_packet_alloc();
    AVPacket *next = av_packet_alloc(), *out = av_packet_alloc(), *held = av_packet_alloc();
    int size = strlen(payload) / 2;
    int pad_entries = limit > 1 ? 4 : 0;
    uint8_t *saved_payload = NULL, *saved_side = NULL;
    size_t saved_side_size = 0;
    int saved_size = 0;
    CHECK(descriptor && bsf && in && kept && next && out && held);
    CHECK(av_bsf_alloc(bsf, &ctx) == 0);
    ctx->par_in->codec_id = descriptor->id;
    ctx->par_in->codec_type = descriptor->type;
    ctx->time_base_in = (AVRational){1, 90};
    CHECK(av_opt_set_int(ctx->priv_data, !strcmp(filter, "remove_extra") ? "freq" : "remove",
                         option, 0) == 0);
    CHECK(av_bsf_init(ctx) == 0);
    CHECK(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    CHECK(av_new_packet(in, size) == 0);
    for (int i = 0; i < size; i++)
        in->data[i] = nibble(payload[2*i]) * 16 + nibble(payload[2*i+1]);
    in->pts = 100;
    in->dts = 80;
    in->pos = 12;
    in->duration = 6;
    in->flags = AV_PKT_FLAG_DISCARD | (key ? AV_PKT_FLAG_KEY : 0);
    in->stream_index = 3;
    in->opaque_ref = av_buffer_alloc(1);
    CHECK(in->opaque_ref);
    if (prior) {
        uint8_t *previous = av_packet_new_side_data(in, AV_PKT_DATA_NEW_EXTRADATA, 1);
        CHECK(previous);
        *previous = 0xee;
    }
    uint8_t *marker = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 1);
    CHECK(marker);
    *marker = 0xad;
    if (pad_entries) {
        const enum AVPacketSideDataType types[] = {
            AV_PKT_DATA_SKIP_SAMPLES, AV_PKT_DATA_METADATA_UPDATE,
            AV_PKT_DATA_CPB_PROPERTIES, AV_PKT_DATA_PALETTE,
        };
        for (int i = 0; i < pad_entries; i++) {
            uint8_t *entry = av_packet_new_side_data(in, types[i], 1);
            CHECK(entry);
            *entry = 0x40 + i;
        }
        /* Warm the codec parser before refusing the side-data array growth. */
        CHECK(av_packet_ref(next, in) == 0 && av_bsf_send_packet(ctx, next) == 0);
        CHECK(av_bsf_receive_packet(ctx, out) == 0);
        av_packet_unref(out);
    }
    CHECK(av_packet_ref(kept, in) == 0);
    CHECK(av_packet_ref(next, in) == 0);
    next->pts++;
    CHECK(av_bsf_send_packet(ctx, in) == 0);
    CHECK(!in->buf && !in->side_data_elems);
    CHECK(av_bsf_send_packet(ctx, next) == AVERROR(EAGAIN));
    CHECK(next->buf && next->pts == 101);

    for (int pass = 0; pass < 2; pass++) {
        if (limit && !pass)
            av_max_alloc(limit);
        int ret = av_bsf_receive_packet(ctx, out);
        av_max_alloc(INT_MAX);
        printf("%s %d %s ", name, pass, status(ret));
        if (ret == 0) {
            CHECK(out->buf && out->pts == 100 + pass && out->dts == 80 && out->pos == 12);
            CHECK(out->duration == 6 && out->flags == kept->flags && out->stream_index == 3);
            CHECK(out->opaque_ref && out->opaque_ref->buffer == kept->opaque_ref->buffer);
            hex(out->data, out->size);
            putchar(' ');
            size_t n;
            const uint8_t *side = av_packet_get_side_data(out, AV_PKT_DATA_NEW_EXTRADATA, &n);
            if (side) {
                hex(side, n);
                for (size_t i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++)
                    CHECK(side[n + i] == 0);
            } else {
                putchar('-');
            }
            int marker_index = side && prior;
            CHECK(out->side_data_elems == 1 + pad_entries + !!side);
            CHECK(out->side_data[marker_index].type == AV_PKT_DATA_STRINGS_METADATA);
            CHECK(out->side_data[marker_index].size == 1 && out->side_data[marker_index].data[0] == 0xad);
            if (out->buf->buffer == kept->buf->buffer)
                printf(" ref:%td", out->data - kept->data);
            else
                printf(" new");
            if (!pass) {
                saved_size = out->size;
                if (saved_size) {
                    saved_payload = av_memdup(out->data, saved_size);
                    CHECK(saved_payload);
                }
                if (n) {
                    saved_side_size = n;
                    saved_side = av_memdup(side, n);
                    CHECK(saved_side);
                }
                av_packet_move_ref(held, out);
            } else
                av_packet_unref(out);
        } else {
            CHECK(ret == AVERROR_INVALIDDATA || ret == AVERROR_PATCHWELCOME || ret == AVERROR(ENOMEM));
            CHECK(!out->buf && !out->side_data_elems && !out->size);
            printf("- - -");
        }
        putchar('\n');
        CHECK(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
        if (!pass)
            CHECK(av_bsf_send_packet(ctx, next) == 0);
    }
    CHECK(av_bsf_send_packet(ctx, NULL) == 0);
    CHECK(av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
    av_bsf_flush(ctx);
    CHECK(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    av_bsf_free(&ctx);
    for (int i = 0; i < size; i++)
        CHECK(kept->data[i] == nibble(payload[2*i]) * 16 + nibble(payload[2*i+1]));
    if (prior)
        CHECK(kept->side_data[0].data[0] == 0xee);
    if (held->buf) {
        CHECK(held->opaque_ref->buffer == kept->opaque_ref->buffer);
        CHECK(held->size == saved_size);
        if (saved_size)
            CHECK(memcmp(held->data, saved_payload, saved_size) == 0);
        size_t n;
        const uint8_t *side = av_packet_get_side_data(held, AV_PKT_DATA_NEW_EXTRADATA, &n);
        CHECK(n == saved_side_size);
        if (n)
            CHECK(memcmp(side, saved_side, n) == 0);
    }
    av_free(saved_side);
    av_free(saved_payload);
    av_packet_free(&held);
    av_packet_free(&out);
    av_packet_free(&next);
    av_packet_free(&kept);
    av_packet_free(&in);
}

int main(void)
{
    char *line = NULL;
    size_t line_size = 0;
    av_log_set_level(AV_LOG_QUIET);
    while (getline(&line, &line_size, stdin) >= 0) {
        char *fields[8], *save;
        size_t i = 0;
        for (char *p = strtok_r(line, " \n", &save); p && i < 8; p = strtok_r(NULL, " \n", &save))
            fields[i++] = p;
        if (i != 8) return 2;
        run(fields[0], fields[1], fields[2], atoi(fields[3]), atoi(fields[4]),
            atoi(fields[5]), atoi(fields[6]), fields[7]);
    }
    free(line);
    return ferror(stdin) ? 1 : 0;
}
