/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/bsf.h"
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

typedef struct Owner {
    unsigned id, released;
    AVBuffer *buffer;
    struct Owner *previous;
} Owner;

static Owner *owners;
static unsigned inputs, releases, outputs;
static FILE *payloads;

static void released(void *opaque, uint8_t *data)
{
    Owner *owner = opaque;
    assert(!owner->released);
    owner->released = 1;
    releases++;
    av_free(data);
}

static void logger(void *ptr, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR)
        vprintf(fmt, args);
}

static AVBSFContext *open_filter(const char *name)
{
    AVBSFContext *ctx = NULL;
    assert(!av_bsf_list_parse_str(name, &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = AV_CODEC_ID_VP9;
    ctx->time_base_in = (AVRational){ 1, 90000 };
    assert(!av_bsf_init(ctx));
    return ctx;
}

/* Give the input an interior data pointer and independently observable
 * ownership, timestamps and side data. av_bsf_send_packet consumes it. */
static void send_data(AVBSFContext *ctx, const uint8_t *data, int size)
{
    AVPacket *p = av_packet_alloc();
    assert(p);
    unsigned id = ++inputs;
    if (size) {
        Owner *owner = calloc(1, sizeof(*owner));
        uint8_t *base = av_mallocz(5 + size + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(base && owner);
        owner->id = id;
        owner->previous = owners;
        owners = owner;
        p->buf = av_buffer_create(base, 5 + size + AV_INPUT_BUFFER_PADDING_SIZE, released, owner, 0);
        assert(p->buf);
        owner->buffer = p->buf->buffer;
        p->data = base + 5;
        p->size = size;
        memcpy(p->data, data, size);
        p->opaque = owner;
    }
    p->pts = id * 7;
    p->dts = -((int64_t)id * 2);
    p->duration = 13 + id;
    p->pos = id + 519;
    p->time_base = (AVRational){ 1, 128 };
    p->flags = id & 1 ? AV_PKT_FLAG_KEY : AV_PKT_FLAG_DISCARD;
    p->opaque_ref = av_buffer_alloc(1);
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(side && p->opaque_ref);
    *p->opaque_ref->data = id ^ 91;
    side[0] = 19; side[1] = id; side[2] = size;
    assert(!av_bsf_send_packet(ctx, p));
    assert(!p->data && !p->buf && !p->opaque_ref && !p->side_data_elems);
    av_packet_free(&p);
}

static void describe(AVPacket *p)
{
    Owner *body = NULL, *props = p->opaque;
    for (Owner *o = owners; o; o = o->previous)
        if (!o->released && p->buf && o->buffer == p->buf->buffer)
            body = o;
    printf("packet %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d/%d "
           "owner=%u offset=%td bufrefs=%d props=%u opaque=%u/%d ",
           p->size, p->pts, p->dts, p->duration, p->pos, p->flags,
           p->time_base.num, p->time_base.den, body ? body->id : 0,
           p->buf ? p->data - p->buf->data : 0,
           p->buf ? av_buffer_get_ref_count(p->buf) : 0, props ? props->id : 0,
           p->opaque_ref ? p->opaque_ref->data[0] : 0,
           p->opaque_ref ? av_buffer_get_ref_count(p->opaque_ref) : 0);
    for (int i = 0; i < p->side_data_elems; i++) {
        AVPacketSideData side = p->side_data[i];
        printf("side=%d/%zu/", side.type, side.size);
        for (size_t j = 0; j < side.size; j++)
            printf("%02x", side.data[j]);
    }
    putchar('\n');
    if (p->size)
        assert(fwrite(p->data, 1, p->size, payloads) == (size_t)p->size);
}

static AVPacket *receive_limited(AVBSFContext *ctx, int wanted, int hold, size_t limit)
{
    AVPacket *out = av_packet_alloc();
    assert(out);
    av_max_alloc(limit);
    int ret = av_bsf_receive_packet(ctx, out);
    av_max_alloc(SIZE_MAX);
    printf("receive %d releases=%u\n", ret, releases);
    if (ret != wanted) {
        fprintf(stderr, "input %u: expected receive %d, got %d\n", inputs, wanted, ret);
        exit(1);
    }
    if (!ret) {
        outputs++;
        describe(out);
    } else {
        assert(!out->buf && !out->size && !out->side_data_elems);
    }
    if (!hold)
        av_packet_free(&out);
    return out;
}

static AVPacket *receive(AVBSFContext *ctx, int wanted, int hold)
{
    return receive_limited(ctx, wanted, hold, SIZE_MAX);
}

static void raw(AVBSFContext *ctx, int size, unsigned header)
{
    uint8_t *bytes = av_malloc(size);
    assert(bytes);
    for (int n = 0; n < size; n++)
        bytes[n] = (n * 17 + 31) & 127;
    bytes[0] = header;
    send_data(ctx, bytes, size);
    av_free(bytes);
}

static void split_index(AVBSFContext *ctx, int count, int width, int first, int padding)
{
    uint8_t data[80];
    int at = 0, marker = 0xc0 | (width - 1) << 3 | (count - 1);
    for (int n = 0; n < count; n++) {
        data[at++] = first ^ (n * 3);
        data[at++] = 0x22;
    }
    memset(data + at, 0x53, padding);
    at += padding;
    data[at++] = marker;
    for (int n = 0; n < count; n++)
        for (int j = 0; j < width; j++)
            data[at++] = j ? 0 : 2;
    data[at++] = marker;
    send_data(ctx, data, at);
}

static void split_cases(void)
{
    AVBSFContext *ctx = open_filter("vp9_superframe_split");
    for (int header = 0; header < 256; header++) {
        int count = 1 + header % 8, width = 1 + (header / 8) % 4;
        split_index(ctx, count, width, header, header % 3);
        for (int n = 0; n < count; n++)
            receive(ctx, 0, 0);
        receive(ctx, AVERROR(EAGAIN), 0);
    }
    /* Zero, excess, signed-negative, broken marker and unindexed packets. */
    uint8_t bad[][8] = {{0x82, 0xc0, 0, 0xc0}, {0x82, 0xc0, 2, 0xc0},
                        {0x82, 0xd8, 0, 0, 0, 0x80, 0xd8}, {0x82, 0, 1, 0xc0}};
    for (int i = 0; i < 4; i++) {
        send_data(ctx, bad[i], i == 2 ? 7 : 4);
        receive(ctx, i == 3 ? 0 : AVERROR(EINVAL), 0);
    }
    send_data(ctx, NULL, 0);
    receive(ctx, 0, 0);
    raw(ctx, 3, 0x80);
    receive(ctx, 0, 0);
    split_index(ctx, 3, 2, 0x82, 0);
    AVPacket *held = receive(ctx, 0, 1);
    av_bsf_flush(ctx);
    receive(ctx, AVERROR(EAGAIN), 0);
    split_index(ctx, 2, 4, 0x81, 0);
    receive_limited(ctx, AVERROR(ENOMEM), 0, 1);
    raw(ctx, 3, 0x82);
    receive(ctx, 0, 0);
    av_bsf_free(&ctx);
    describe(held);
    av_packet_free(&held);
}

static void merge_cases(void)
{
    AVBSFContext *ctx = open_filter("vp9_superframe");
    send_data(ctx, NULL, 0);
    receive(ctx, 0, 0);
    raw(ctx, 2, 0x82);
    receive(ctx, 0, 0);
    split_index(ctx, 4, 3, 0x80, 0);
    receive(ctx, 0, 0);
    for (int n = 2; n <= 7; n++) {
        for (int i = 1; i < n; i++) {
            raw(ctx, i * 5, 0x80);
            receive(ctx, AVERROR(EAGAIN), 0);
        }
        int sizes[] = {1, 255, 256, 65535, 65536, 16777216};
        raw(ctx, sizes[n - 2], 0x82);
        receive(ctx, 0, 0);
    }
    raw(ctx, 4, 0x80);
    receive(ctx, AVERROR(EAGAIN), 0);
    split_index(ctx, 2, 2, 0x82, 0);
    receive(ctx, AVERROR(ENOSYS), 0);
    send_data(ctx, NULL, 0);
    receive(ctx, AVERROR_INVALIDDATA, 0);
    raw(ctx, 350, 0x82);
    receive_limited(ctx, AVERROR(ENOMEM), 0, 90);
    raw(ctx, 9, 0x82);
    receive(ctx, 0, 0);
    for (int n = 0; n < 7; n++) {
        raw(ctx, 5, 0x80);
        receive(ctx, AVERROR(EAGAIN), 0);
    }
    raw(ctx, 3, 0x82);
    receive(ctx, AVERROR_INVALIDDATA, 0);
    assert(!av_bsf_send_packet(ctx, NULL));
    receive(ctx, AVERROR_EOF, 0);
    av_bsf_flush(ctx);
    raw(ctx, 3, 0x82);
    receive(ctx, 0, 0);
    raw(ctx, 3, 0x80);
    receive(ctx, AVERROR(EAGAIN), 0);
    av_bsf_free(&ctx);
}

int main(int argc, char **argv)
{
    assert(argc == 2 && (payloads = fopen(argv[1], "wb")));
    av_log_set_callback(logger);
    split_cases();
    merge_cases();
    AVBSFContext *chain = open_filter("vp9_superframe_split,vp9_superframe");
    split_index(chain, 2, 4, 0x80, 0);
    receive(chain, 0, 0);
    assert(!av_bsf_send_packet(chain, NULL));
    receive(chain, AVERROR_EOF, 0);
    av_bsf_free(&chain);
    while (owners) {
        Owner *next = owners->previous;
        assert(owners->released);
        free(owners);
        owners = next;
    }
    printf("%u inputs, %u outputs, %u custom buffers released\n", inputs, outputs, releases);
    return fclose(payloads) != 0;
}
