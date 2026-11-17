/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/packet_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

typedef struct Context {
    AVPacket **owner;
    PacketList *queue;
    int calls;
} Context;

static void finish(void *opaque, uint8_t *data)
{
    Context *ctx = opaque;
    ++ctx->calls;
    av_free(data);
    if (ctx->owner) av_packet_free(ctx->owner);
    if (ctx->queue) avpriv_packet_list_free(ctx->queue);
}
static void attach(AVPacket *pkt, Context *ctx)
{
    uint8_t *data = av_mallocz(96);
    pkt->buf = av_buffer_create(data, 96, finish, ctx, 0);
    av_assert0(pkt->buf);
    pkt->data = data;
    pkt->size = 1;
}
static int partial_copy(AVPacket *dst, const AVPacket *src)
{
    attach(dst, src->opaque);
    return AVERROR(EIO);
}
int main(int argc, char **argv)
{
    av_assert0(argc == 2);
    PacketList queue = {0};
    AVPacket *p = av_packet_alloc();
    Context ctx = {0};
    if (!strcmp(argv[1], "owner")) {
        ctx.owner = &p;
        attach(p, &ctx);
        av_packet_free(&p);
    } else if (!strcmp(argv[1], "queue")) {
        ctx.queue = &queue;
        attach(p, &ctx);
        av_assert0(!avpriv_packet_list_put(&queue, p, NULL, 0));
        av_assert0(!avpriv_packet_list_put(&queue, p, NULL, 0));
        avpriv_packet_list_free(&queue);
    } else if (!strcmp(argv[1], "refused-copy")) {
        p->opaque = &ctx;
        av_assert0(avpriv_packet_list_put(&queue, p, partial_copy, 0) == AVERROR(EIO));
    } else {
        return 2;
    }
    av_packet_free(&p);
    printf("%s: %d callback, empty=%d\n", argv[1], ctx.calls, !queue.head && !queue.tail);
    return ctx.calls != 1 || queue.head || queue.tail;
}
