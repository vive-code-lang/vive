/* SPDX-License-Identifier: LGPL-2.1-or-later
 * A decoder may return multiple frames and an error from a single packet. */
#include "config.h"
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/decode.h"
#include "libavcodec/thread.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

typedef struct PacketOutput {
    int sequence, remaining, next, terminal;
    unsigned id;
    void *shared;
} PacketOutput;

static int receive(AVCodecContext *ctx, AVFrame *frame)
{
    PacketOutput *q = ctx->priv_data;
    if (!q->remaining) {
        if (q->terminal) {
            int rc = q->terminal;
            q->terminal = 0;
            return rc;
        }
        AVPacket *packet = av_packet_alloc();
        av_assert0(packet);
        int rc = ff_decode_get_packet(ctx, packet);
        if (rc >= 0) {
            if (ffcodec(ctx->codec)->update_thread_context)
                ff_thread_finish_setup(ctx);
            q->sequence = packet->data[0];
            q->remaining = packet->data[1];
            q->next = 0;
            q->terminal = packet->data[2] ? AVERROR_INVALIDDATA : 0;
        }
        av_packet_free(&packet);
        if (rc < 0) return rc;
        if (!q->remaining) return AVERROR(EAGAIN);
    }
    frame->format = AV_PIX_FMT_GRAY8;
    frame->width = frame->height = 8;
    int rc = av_frame_get_buffer(frame,0);
    if (rc < 0) return rc;
    frame->data[0][0] = q->sequence * 8 + q->next++;
    frame->pts = frame->data[0][0];
    q->remaining--;
    return 0;
}

static unsigned initialized, closed, failed_worker, limited_worker, clone_side, closes[10];

static int open_worker(AVCodecContext *ctx)
{
    PacketOutput *q = ctx->priv_data;
    q->id = ++initialized;
    if (q->id == failed_worker) return AVERROR_EXTERNAL;
    if (ff_thread_sync_ref(ctx, offsetof(PacketOutput, shared)) != FF_THREAD_IS_COPY)
        q->shared = av_refstruct_allocz(16);
    av_assert0(q->shared);
    if (limited_worker == q->id) {
        if (clone_side)
            av_assert0(av_frame_side_data_new(&ctx->decoded_side_data, &ctx->nb_decoded_side_data,
                                              AV_FRAME_DATA_SEI_UNREGISTERED, 16, 0));
        av_max_alloc(1);
    }
    return 0;
}

static int close_worker(AVCodecContext *ctx)
{
    PacketOutput *q = ctx->priv_data;
    if (q->id) {
        closes[closed++] = q->id;
        av_refstruct_unref(&q->shared);
    }
    return 0;
}

static void flush(AVCodecContext *ctx)
{
    PacketOutput *q = ctx->priv_data;
    q->sequence = q->remaining = q->next = q->terminal = 0;
}

static const FFCodec many = {
    .p.name = "frame-queue-check",
    .p.type = AVMEDIA_TYPE_VIDEO,
    .p.id = AV_CODEC_ID_RAWVIDEO,
    .p.capabilities = AV_CODEC_CAP_FRAME_THREADS | AV_CODEC_CAP_DELAY,
    .priv_data_size = sizeof(PacketOutput),
    .init = open_worker,
    .close = close_worker,
    .flush = flush,
    FF_CODEC_RECEIVE_FRAME_CB(receive),
};

static int sync_worker(AVCodecContext *dst, const AVCodecContext *src)
{
    const PacketOutput *a = dst->priv_data, *b = src->priv_data;
    av_assert0(a->shared && a->shared == b->shared);
    return 0;
}

static int sync_user(AVCodecContext *dst, const AVCodecContext *src)
{
    dst->level = ((const PacketOutput *)src->priv_data)->id;
    return 0;
}

static void run(int count, int synchronous)
{
    FFCodec codec = many;
    if (synchronous) {
        codec.update_thread_context = sync_worker;
        codec.update_thread_context_for_user = sync_user;
    }
    initialized = closed = failed_worker = limited_worker = 0;
    AVCodecContext *ctx = avcodec_alloc_context3(&codec.p);
    AVFrame *f = av_frame_alloc();
    AVPacket *packet = av_packet_alloc();
    av_assert0(ctx && f && packet);
    ctx->width=ctx->height=8; ctx->pix_fmt=AV_PIX_FMT_GRAY8;
    ctx->thread_count=count; ctx->thread_type=FF_THREAD_FRAME;
    av_assert0(avcodec_open2(ctx,&codec.p,NULL)==0 && ctx->active_thread_type==FF_THREAD_FRAME);
    unsigned produced=0, errors=0;
    for (unsigned epoch=0;epoch<3;epoch++) {
        for (unsigned i=0;i<=11;i++) {
            if (i<11) {
                av_assert0(av_new_packet(packet,3)==0);
                packet->data[0]=i+epoch;
                packet->data[1]=(i*5+epoch)%6;
                packet->data[2]=(i%4)==2;
                packet->pts=i;
            }
            int rc=avcodec_send_packet(ctx, i<11?packet:NULL);
            printf("send %u %u %d\n",epoch,i,rc);
            av_packet_unref(packet);
            for (;;) {
                unsigned flags = synchronous && (epoch != 1 || (i & 1)) ? AV_CODEC_RECEIVE_FRAME_FLAG_SYNCHRONOUS : 0;
                rc=avcodec_receive_frame_flags(ctx,f,flags);
                if (rc==AVERROR_INVALIDDATA) { errors++; printf("error\n"); continue; }
                if (rc<0) { printf("read %d\n",rc); break; }
                printf("read %d %lld level %d\n",f->data[0][0],(long long)f->pts,ctx->level);
                produced++;
                av_frame_unref(f);
            }
        }
        avcodec_flush_buffers(ctx);
    }
    printf("threads %d synchronous %d produced %u errors %u\n",count,synchronous,produced,errors);
    av_assert0(produced && errors);
    av_frame_free(&f);av_packet_free(&packet);avcodec_free_context(&ctx);
}
static void partial_initialization(void)
{
    for (int cleanup = 0; cleanup < 2; cleanup++) {
        FFCodec c = many;
        if (cleanup) c.caps_internal |= FF_CODEC_CAP_INIT_CLEANUP;
        for (failed_worker = 1; failed_worker <= 5; failed_worker++) {
            AVCodecContext *ctx = avcodec_alloc_context3(&c.p);
            av_assert0(ctx);
            ctx->width = ctx->height = 8;
            ctx->pix_fmt = AV_PIX_FMT_GRAY8;
            ctx->thread_type = FF_THREAD_FRAME;
            ctx->thread_count = 4;
            initialized = closed = 0;
            int rc = avcodec_open2(ctx, &c.p, NULL);
            avcodec_free_context(&ctx);
            printf("init %u cleanup %d rc %d opened %u closed", failed_worker,cleanup,rc,initialized);
            for (unsigned i=0; i<closed; i++) printf(" %u",closes[i]);
            putchar('\n');
        }
    }
}

static void allocation_failure(void)
{
    failed_worker = 0;
    for (clone_side = 0; clone_side <= 1; clone_side++) {
        for (limited_worker = 1; limited_worker <= 3; limited_worker++) {
            AVCodecContext *ctx = avcodec_alloc_context3(&many.p);
            av_assert0(ctx);
            ctx->width = ctx->height = 8;
            ctx->pix_fmt = AV_PIX_FMT_GRAY8;
            ctx->thread_type = FF_THREAD_FRAME;
            ctx->thread_count = 4;
            initialized = closed = 0;
            int rc = avcodec_open2(ctx,&many.p,NULL);
            av_max_alloc(SIZE_MAX);
            avcodec_free_context(&ctx);
            printf("alloc %u clone %u rc %d opened %u closed", limited_worker,clone_side,rc,initialized);
            for (unsigned i=0; i<closed; i++) printf(" %u",closes[i]);
            putchar('\n');
            av_assert0(rc == AVERROR(ENOMEM));
        }
    }
    limited_worker = 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_ERROR);
    partial_initialization();
    allocation_failure();
    for (int synchronous = 0; synchronous < 2; synchronous++) {
        run(2,synchronous);
        run(3,synchronous);
        run(8,synchronous);
    }
    return 0;
}
