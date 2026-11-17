/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/mem.h"

static const char *filter_name;
static int heap;

static void expect(const char *action, int got, int wanted)
{
    if (got != wanted)
        fprintf(stderr, "%s %s: got %d, expected %d\n", filter_name, action, got, wanted);
    assert(got == wanted);
    printf("%s\t%s\t%d\n", filter_name, action, got);
}

static void released(void *opaque, uint8_t *data)
{
    (*(int *)opaque)++;
}

typedef struct Witness {
    AVPacket *p;
    AVBufferRef *payload_peer, *opaque_peer;
    uint8_t data[7 + 4 + AV_INPUT_BUFFER_PADDING_SIZE], opaque, tag;
    uintptr_t side_address;
    int payload_releases, opaque_releases;
} Witness;

static void input(Witness *w, int tag, int refcounted)
{
    uint8_t *side;
    w->p = av_packet_alloc();
    assert(w->p);
    w->tag = tag;
    memcpy(w->data + 7, "Vive", 4);
    w->data[7] = tag;
    w->p->data = w->data + 7;
    w->p->size = 4;
    if (refcounted) {
        w->p->buf = av_buffer_create(w->data, sizeof(w->data), released, &w->payload_releases, 0);
        assert(w->p->buf);
        w->payload_peer = av_buffer_ref(w->p->buf);
        assert(w->payload_peer);
    }
    w->p->pts = 100 + tag;
    w->p->dts = -100 - tag;
    w->p->duration = 4;
    w->p->pos = 1000 + tag;
    w->p->stream_index = 3;
    w->p->time_base = (AVRational){1001, 30000};
    w->p->flags = AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD;
    w->p->opaque = w;
    w->p->opaque_ref = av_buffer_create(&w->opaque, 1, released, &w->opaque_releases, 0);
    assert(w->p->opaque_ref);
    w->opaque_peer = av_buffer_ref(w->p->opaque_ref);
    assert(w->opaque_peer);
    side = av_packet_new_side_data(w->p, AV_PKT_DATA_STRINGS_METADATA, 4);
    assert(side);
    memcpy(side, "v\0X", 4);
    side[2] = tag;
    w->side_address = (uintptr_t)side;
}

static void properties(const AVPacket *p, const Witness *w, int copied)
{
    size_t size;
    const uint8_t *side = av_packet_get_side_data(p, AV_PKT_DATA_STRINGS_METADATA, &size);
    assert(side && size == 4 && p->side_data_elems == 1);
    assert(side[0] == 'v' && side[1] == 0 && side[2] == w->tag && side[3] == 0);
    assert(((uintptr_t)side != w->side_address) == copied);
    assert(p->pts == 100 + w->tag && p->dts == -100 - w->tag && p->duration == 4);
    assert(p->pos == 1000 + w->tag && p->stream_index == 3);
    assert(p->time_base.num == 1001 && p->time_base.den == 30000);
    assert(p->flags == (AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD));
    assert(p->opaque == w && p->opaque_ref->data == &w->opaque);
}

static void empty(const AVPacket *p)
{
    assert(!p->buf && !p->data && !p->size && !p->side_data_elems && !p->opaque && !p->opaque_ref);
}

static void delivered(AVPacket *out, Witness *w)
{
    properties(out, w, heap);
    assert(out->buf && out->size == 4 + (heap ? 2 : 0));
    if (heap)
        assert(out->data[0] == 0 && out->data[1] == 4);
    assert(out->data[heap ? 2 : 0] == w->tag && !memcmp(out->data + (heap ? 3 : 1), "ive", 3));
    assert((out->data == w->data + 7) == (!heap && w->payload_peer != NULL));
    if (w->payload_peer)
        assert(av_buffer_get_ref_count(w->payload_peer) == (heap ? 1 : 2));
    assert(av_buffer_get_ref_count(w->opaque_peer) == 2);
    av_packet_unref(out);
}

static void finish(Witness *w)
{
    av_packet_free(&w->p);
    int had_payload = w->payload_peer != NULL;
    if (had_payload)
        assert(av_buffer_get_ref_count(w->payload_peer) == 1);
    assert(av_buffer_get_ref_count(w->opaque_peer) == 1);
    av_buffer_unref(&w->payload_peer);
    av_buffer_unref(&w->opaque_peer);
    assert(w->payload_releases == had_payload && w->opaque_releases == 1);
}

static void early_and_retry(AVBSFContext *ctx, AVPacket *out)
{
    Witness first = {0}, second = {0};
    input(&first, 'A', 1);
    input(&second, 'B', 0);
    expect("initially empty", av_bsf_receive_packet(ctx, out), AVERROR(EAGAIN));
    expect("queue aliased packet", av_bsf_send_packet(ctx, first.p), 0);
    empty(first.p);
    av_max_alloc(1);
    expect("busy precedes conversion", av_bsf_send_packet(ctx, second.p), AVERROR(EAGAIN));
    properties(second.p, &second, 0);
    assert(second.p->data == second.data + 7 && !second.p->buf);
    if (heap) {
        expect("replacement shell refused", av_bsf_receive_packet(ctx, out), AVERROR(ENOMEM));
        empty(out);
        expect("failed receive keeps queue busy", av_bsf_send_packet(ctx, second.p), AVERROR(EAGAIN));
        assert(av_buffer_get_ref_count(first.payload_peer) == 2);
        av_max_alloc(INT_MAX);
        expect("retry receives same input", av_bsf_receive_packet(ctx, out), 0);
    } else {
        expect("reference receive needs no allocation", av_bsf_receive_packet(ctx, out), 0);
        av_max_alloc(INT_MAX);
    }
    delivered(out, &first);
    av_max_alloc(1);
    expect("make-refcounted refused", av_bsf_send_packet(ctx, second.p), AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    properties(second.p, &second, 0);
    assert(second.p->data == second.data + 7 && !second.p->buf);
    expect("failed send keeps queue empty", av_bsf_receive_packet(ctx, out), AVERROR(EAGAIN));
    expect("retry borrowed packet", av_bsf_send_packet(ctx, second.p), 0);
    empty(second.p);
    second.data[7] = 'Z';
    expect("receive converted bytes", av_bsf_receive_packet(ctx, out), 0);
    delivered(out, &second);
    expect("both inputs drained", av_bsf_receive_packet(ctx, out), AVERROR(EAGAIN));
    finish(&first);
    finish(&second);
}

static void end_before_drain(AVBSFContext *ctx, AVPacket *out, int use_packet)
{
    Witness first = {0}, late = {0};
    int shell_buf_released = 0, opaque_released = 0;
    uint8_t value = 0;
    AVPacket *marker = NULL;
    input(&first, 'C', 1);
    input(&late, 'D', 1);
    if (use_packet) {
        marker = av_packet_alloc();
        assert(marker);
        /* Emptiness ignores a buffer and an opaque reference when both
         * data and side_data are absent. Sending this shell releases both. */
        marker->buf = av_buffer_create(&value, 1, released, &shell_buf_released, 0);
        marker->opaque_ref = av_buffer_create(&value, 1, released, &opaque_released, 0);
        assert(marker->buf && marker->opaque_ref);
    }
    expect("queue before EOF", av_bsf_send_packet(ctx, first.p), 0);
    av_max_alloc(1);
    expect(use_packet ? "empty shell EOF" : "null EOF", av_bsf_send_packet(ctx, marker), 0);
    if (marker) {
        empty(marker);
        assert(shell_buf_released == 1 && opaque_released == 1);
    }
    expect("EOF precedes pending data", av_bsf_receive_packet(ctx, out), AVERROR_EOF);
    empty(out);
    expect("EOF precedes busy", av_bsf_send_packet(ctx, late.p), AVERROR(EINVAL));
    av_max_alloc(INT_MAX);
    properties(late.p, &late, 0);
    assert(late.p->data == late.data + 7 && late.p->buf);
    assert(av_buffer_get_ref_count(first.payload_peer) == 2);
    expect("repeated EOF", av_bsf_send_packet(ctx, NULL), 0);
    av_bsf_flush(ctx);
    assert(av_buffer_get_ref_count(first.payload_peer) == 1 && av_buffer_get_ref_count(first.opaque_peer) == 1);
    expect("flush clears EOF and queue", av_bsf_receive_packet(ctx, out), AVERROR(EAGAIN));
    expect("post-flush input", av_bsf_send_packet(ctx, late.p), 0);
    expect("post-flush output", av_bsf_receive_packet(ctx, out), 0);
    delivered(out, &late);
    av_packet_free(&marker);
    finish(&first);
    finish(&late);
}

static void zero_bytes(AVBSFContext *ctx, AVPacket *out)
{
    Witness side = {0};
    uint8_t present = 0;
    AVPacket *p = av_packet_alloc();
    assert(p);
    input(&side, 'E', 0);
    side.p->data = NULL;
    side.p->size = 0;
    expect("side data alone is input", av_bsf_send_packet(ctx, side.p), 0);
    expect("receive side-data-only packet", av_bsf_receive_packet(ctx, out), 0);
    properties(out, &side, heap);
    assert(out->size == (heap ? 2 : 0) && (!heap || !(out->data[0] | out->data[1])));
    av_packet_unref(out);
    finish(&side);
    p->data = &present;
    expect("nonnull zero-byte data is input", av_bsf_send_packet(ctx, p), 0);
    expect("receive zero-byte data", av_bsf_receive_packet(ctx, out), 0);
    assert(out->size == (heap ? 2 : 0) && !out->side_data_elems);
    av_packet_unref(out);
    av_packet_free(&p);
}

static void downstream_refusal(AVBSFContext *ctx, AVPacket *out)
{
    AVPacket *p = av_packet_alloc();
    assert(p && av_new_packet(p, 2048) == 0);
    expect("queue large subtitle", av_bsf_send_packet(ctx, p), 0);
    /* Allow the queue's replacement AVPacket but deny the subtitle buffer. */
    av_max_alloc(512);
    expect("detached output allocation refused", av_bsf_receive_packet(ctx, out), AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    empty(out);
    expect("detached input consumed", av_bsf_receive_packet(ctx, out), AVERROR(EAGAIN));
    av_packet_free(&p);
}

static const char *status(int ret)
{
    if (!ret) return "OK";
    if (ret == AVERROR(EAGAIN)) return "EAGAIN";
    if (ret == AVERROR(EINVAL)) return "EINVAL";
    if (ret == AVERROR_EOF) return "EOF";
    return "unexpected";
}

static void pending_first(AVBSFContext *ctx, AVPacket *out)
{
    Witness first = {0}, late = {0};
    input(&first, 'F', 1);
    input(&late, 'G', 1);
    assert(av_bsf_send_packet(ctx, first.p) == 0 && av_bsf_send_packet(ctx, NULL) == 0);
    int send = av_bsf_send_packet(ctx, late.p);
    int receive = av_bsf_receive_packet(ctx, out);
    printf("%s\t%s\t%s\n", filter_name, status(send), status(receive));
    properties(late.p, &late, 0);
    if (receive == 0)
        delivered(out, &first);
    av_bsf_flush(ctx);
    finish(&first);
    finish(&late);
}

int main(int argc, char **argv)
{
    const char *const filters[] = { "null", "text2movsub" };
    for (int i = 0; i < 2; i++) {
        AVBSFContext *ctx = NULL;
        AVPacket *out = av_packet_alloc();
        filter_name = filters[i];
        heap = i;
        const AVBitStreamFilter *filter = av_bsf_get_by_name(filter_name);
        assert(filter && out && av_bsf_alloc(filter, &ctx) == 0);
        ctx->par_in->codec_id = AV_CODEC_ID_TEXT;
        ctx->par_in->codec_type = AVMEDIA_TYPE_SUBTITLE;
        ctx->time_base_in = (AVRational){1001, 30000};
        if (argc == 2 && !strcmp(argv[1], "pending-first")) {
            assert(av_bsf_init(ctx) == 0);
            pending_first(ctx, out);
        } else {
            assert(argc == 1);
            expect("initialize", av_bsf_init(ctx), 0);
            early_and_retry(ctx, out);
            end_before_drain(ctx, out, 0);
            end_before_drain(ctx, out, 1);
            zero_bytes(ctx, out);
            if (heap)
                downstream_refusal(ctx, out);
        }
        av_packet_free(&out);
        av_bsf_free(&ctx);
    }
    return 0;
}
