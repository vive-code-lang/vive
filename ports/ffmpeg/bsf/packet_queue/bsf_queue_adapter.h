/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_queue.h>

typedef struct QueueTransfer {
    FFBSFContext *queue;
    AVPacket *packet;
    AVPacket **destination;
    int error;
} QueueTransfer;

static QueueTransfer *queue_transfer(uint64_t ref)
{
    return (QueueTransfer *)(uintptr_t)ref;
}

bool ff_vive_bsf_seal(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    if (op->packet)
        av_packet_unref(op->packet);
    op->queue->eof = 1;
    return true;
}

bool ff_vive_bsf_after_eof(uint64_t ref)
{
    av_log(queue_transfer(ref)->queue, AV_LOG_ERROR, "A non-NULL packet sent after an EOF.\n");
    return true;
}

bool ff_vive_bsf_refcount_input(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    op->error = av_packet_make_refcounted(op->packet);
    return op->error >= 0;
}

bool ff_vive_bsf_store(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    av_packet_move_ref(op->queue->buffer_pkt, op->packet);
    return true;
}

bool ff_vive_bsf_new_shell(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    op->packet = av_packet_alloc();
    if (!op->packet)
        op->error = AVERROR(ENOMEM);
    return !!op->packet;
}

bool ff_vive_bsf_exchange(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    *op->destination = op->queue->buffer_pkt;
    op->queue->buffer_pkt = op->packet;
    return true;
}

bool ff_vive_bsf_take_ref(uint64_t ref)
{
    QueueTransfer *op = queue_transfer(ref);
    av_packet_move_ref(op->packet, op->queue->buffer_pkt);
    return true;
}

static int queue_status(uint64_t status)
{
    static const int errors[] = { 0, AVERROR(EAGAIN), AVERROR_EOF, AVERROR(EINVAL) };
    return errors[status];
}

int av_bsf_send_packet(AVBSFContext *ctx, AVPacket *pkt)
{
    FFBSFContext *s = ffbsfcontext(ctx);
    QueueTransfer op = { .queue = s, .packet = pkt };
    uint64_t status;
    return vive_bsf_queue_send((uintptr_t)&op, s->eof, !AVPACKET_IS_EMPTY(s->buffer_pkt),
                               !pkt || AVPACKET_IS_EMPTY(pkt), &status)
           ? queue_status(status) : op.error;
}

static int queue_receive(AVBSFContext *ctx, AVPacket *out, AVPacket **detached)
{
    FFBSFContext *s = ffbsfcontext(ctx);
    QueueTransfer op = { .queue = s, .packet = out, .destination = detached };
    uint64_t status;
    return vive_bsf_queue_receive((uintptr_t)&op, s->eof, !AVPACKET_IS_EMPTY(s->buffer_pkt),
                                  !!detached, &status) ? queue_status(status) : op.error;
}

int ff_bsf_get_packet(AVBSFContext *ctx, AVPacket **out)
{
    return queue_receive(ctx, NULL, out);
}

int ff_bsf_get_packet_ref(AVBSFContext *ctx, AVPacket *out)
{
    return queue_receive(ctx, out, NULL);
}
