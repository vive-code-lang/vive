/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Public AVBSF client. Each receive has an independent expected result. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/mem.h"

typedef struct Owner {
    unsigned id, released;
    AVBuffer *buffer;
    struct Owner *next;
} Owner;

static Owner *owners;
static unsigned ninput, noutput, nreceive, nreleased;
static AVBSFContext *ctx;
static AVPacket *held;

static void release(void *arg, uint8_t *base)
{
    Owner *owner = arg;
    assert(!owner->released);
    owner->released = 1;
    nreleased++;
    av_free(base);
}

static void logger(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_VERBOSE)
        vprintf(fmt, args);
}

static int unhex(const char *text, uint8_t **data)
{
    if (!strcmp(text, "-")) {
        *data = NULL;
        return 0;
    }
    size_t len = strlen(text) / 2;
    *data = av_mallocz(len + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(*data);
    for (size_t i = 0; i < len; i++) {
        unsigned value;
        assert(sscanf(text + 2 * i, "%2x", &value) == 1);
        (*data)[i] = value;
    }
    return len;
}

static void send_input(const char *hex, int timed)
{
    uint8_t *data;
    int size = unhex(hex, &data);
    AVPacket *pkt = av_packet_alloc();
    Owner *owner = calloc(1, sizeof(*owner));
    assert(pkt && owner);
    owner->id = ++ninput;
    owner->next = owners;
    owners = owner;
    uint8_t *base = av_mallocz(7 + size + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(base);
    pkt->buf = av_buffer_create(base, 7 + size + AV_INPUT_BUFFER_PADDING_SIZE, release, owner, 0);
    assert(pkt->buf);
    owner->buffer = pkt->buf->buffer;
    pkt->data = base + 7;
    if (size)
        memcpy(pkt->data, data, size);
    av_free(data);
    pkt->size = size;
    pkt->pts = timed ? 37 * owner->id : AV_NOPTS_VALUE;
    pkt->dts = -(int64_t)owner->id;
    pkt->duration = 2 * owner->id;
    pkt->flags = owner->id & 1 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISCARD;
    pkt->pos = 311 + owner->id;
    pkt->time_base = (AVRational){ 1, 90 };
    pkt->opaque = owner;
    pkt->opaque_ref = av_buffer_alloc(1);
    uint8_t *side = av_packet_new_side_data(pkt, AV_PKT_DATA_STRINGS_METADATA, 2);
    assert(side && pkt->opaque_ref);
    side[0] = owner->id;
    side[1] = size;
    pkt->opaque_ref->data[0] = owner->id + 19;
    assert(!av_bsf_send_packet(ctx, pkt));
    assert(!pkt->buf && !pkt->side_data_elems && !pkt->opaque_ref);
    av_packet_free(&pkt);
}

static void describe(const AVPacket *pkt)
{
    Owner *prop = pkt->opaque, *body = NULL;
    for (Owner *o = owners; o; o = o->next)
        if (!o->released && pkt->buf && o->buffer == pkt->buf->buffer)
            body = o;
    printf("out=%d pts=%"PRId64" dts=%"PRId64" duration=%"PRId64" pos=%"PRId64
           " flags=%d tb=%d/%d props=%u body=%u offset=%td refs=%d opaque=%d/%d side=",
           pkt->size, pkt->pts, pkt->dts, pkt->duration, pkt->pos, pkt->flags,
           pkt->time_base.num, pkt->time_base.den, prop ? prop->id : 0, body ? body->id : 0,
           pkt->data - pkt->buf->data, av_buffer_get_ref_count(pkt->buf),
           pkt->opaque_ref ? pkt->opaque_ref->data[0] : -1,
           pkt->opaque_ref ? av_buffer_get_ref_count(pkt->opaque_ref) : 0);
    for (int i = 0; i < pkt->side_data_elems; i++) {
        printf("%d/", pkt->side_data[i].type);
        for (size_t j = 0; j < pkt->side_data[i].size; j++)
            printf("%02x", pkt->side_data[i].data[j]);
    }
    putchar('\n');
}

static void receive(const char *expected, const char *hex, int keep, int limit)
{
    int status = !strcmp(expected, "ok") ? 0 : !strcmp(expected, "again") ? AVERROR(EAGAIN) :
                 !strcmp(expected, "eof") ? AVERROR_EOF : !strcmp(expected, "oom") ?
                 AVERROR(ENOMEM) : AVERROR_INVALIDDATA;
    AVPacket *pkt = av_packet_alloc();
    assert(pkt);
    if (limit)
        av_max_alloc(limit);
    int got = av_bsf_receive_packet(ctx, pkt);
    if (limit)
        av_max_alloc(INT_MAX);
    printf("receive %u %d\n", ++nreceive, got);
    if (got != status) {
        fprintf(stderr, "receive %u expected %s (%d), got %d\n", nreceive, expected, status, got);
        exit(1);
    }
    if (!got) {
        uint8_t *data;
        int size = unhex(hex, &data);
        if (pkt->size != size || (size && memcmp(pkt->data, data, size))) {
            fprintf(stderr, "receive %u expected %d bytes, got %d\n", nreceive, size, pkt->size);
            exit(1);
        }
        av_free(data);
        describe(pkt);
        noutput++;
        if (keep) {
            assert(!held);
            held = pkt;
            return;
        }
    }
    av_packet_free(&pkt);
}

int main(void)
{
    char *line = NULL;
    size_t cap = 0;
    av_log_set_callback(logger);
    while (getline(&line, &cap, stdin) >= 0) {
        char *op = strtok(line, " \n");
        if (!strcmp(op, "open")) {
            const char *name = strtok(NULL, " \n");
            const char *extra = strtok(NULL, " \n");
            assert(!ctx && !av_bsf_list_parse_str(name, &ctx));
            ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
            ctx->par_in->codec_id = strstr(name, "evc") ? AV_CODEC_ID_EVC : AV_CODEC_ID_AV1;
            ctx->time_base_in = (AVRational){ 1, 90000 };
            ctx->par_in->extradata_size = unhex(extra, &ctx->par_in->extradata);
            assert(!av_bsf_init(ctx));
        } else if (!strcmp(op, "send")) {
            int timed = atoi(strtok(NULL, " \n"));
            send_input(strtok(NULL, " \n"), timed);
        } else if (!strcmp(op, "receive")) {
            const char *expected = strtok(NULL, " \n"), *hex = strtok(NULL, " \n");
            int keep = atoi(strtok(NULL, " \n")), limit = atoi(strtok(NULL, " \n"));
            receive(expected, hex, keep, limit);
        } else if (!strcmp(op, "eof")) {
            assert(!av_bsf_send_packet(ctx, NULL));
        } else if (!strcmp(op, "flush")) {
            av_bsf_flush(ctx);
        } else if (!strcmp(op, "close")) {
            av_bsf_free(&ctx);
        } else {
            assert(!strcmp(op, "release") && held);
            describe(held);
            av_packet_free(&held);
        }
    }
    assert(!ctx && !held);
    printf("%u inputs, %u outputs, %u receives, %u released\n", ninput, noutput, nreceive, nreleased);
    free(line);
    while (owners) {
        Owner *next = owners->next;
        if (!owners->released)
            printf("outstanding input %u\n", owners->id);
        free(owners);
        owners = next;
    }
    return 0;
}
