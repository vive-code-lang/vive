/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_DELIVERY_ADAPTER_H
#define VIVE_MKV_DELIVERY_ADAPTER_H
#include "mkv_delivery.h"
#include "libavcodec/packet_internal.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"

bool vmqd_allocate(uint64_t *node)
{
    PacketListEntry *p = av_malloc(sizeof(*p));
    if (!p)
        return false;
    p->next = NULL;
    *node = (uintptr_t)p;
    return true;
}

bool vmqd_cancel(uint64_t node)
{
    av_free((void *)(uintptr_t)node);
    return true;
}

bool vmqd_fill(uint64_t node, uint64_t src, uint64_t *why)
{
    PacketListEntry *p = (void *)(uintptr_t)node;
    AVPacket *pkt = (void *)(uintptr_t)src;
    int ret = av_packet_make_refcounted(pkt);
    if (ret < 0) {
        *why = ret;
        return false;
    }
    av_packet_move_ref(&p->pkt, pkt);
    return true;
}

bool vmqd_link(uint64_t from, uint64_t to)
{
    PacketListEntry *p = (void *)(uintptr_t)from;
    p->next = (void *)(uintptr_t)to;
    return true;
}

bool vmqd_take(uint64_t node, uint64_t dst, uint64_t *next)
{
    PacketListEntry *p = (void *)(uintptr_t)node;
    *next = (uintptr_t)p->next;
    av_packet_move_ref((AVPacket *)(uintptr_t)dst, &p->pkt);
    av_free(p);
    return true;
}

bool vmqd_release(uint64_t node, uint64_t *next)
{
    PacketListEntry *p = (void *)(uintptr_t)node;
    *next = (uintptr_t)p->next;
    av_packet_unref(&p->pkt);
    av_free(p);
    return true;
}

static int matroska_queue_put(PacketList *q, AVPacket *pkt)
{
    uint64_t first, last, status;
    av_assert0(vive_mkv_queue_push((uintptr_t)q->head, (uintptr_t)q->tail, (uintptr_t)pkt,
                                   AVERROR(ENOMEM), &first, &last, &status));
    q->head = (void *)(uintptr_t)first;
    q->tail = (void *)(uintptr_t)last;
    return (int64_t)status;
}

static int matroska_queue_pop(PacketList *q, AVPacket *pkt)
{
    uint64_t first, last, found;
    av_assert0(vive_mkv_queue_pop((uintptr_t)q->head, (uintptr_t)q->tail, (uintptr_t)pkt,
                                  &first, &last, &found));
    q->head = (void *)(uintptr_t)first;
    q->tail = (void *)(uintptr_t)last;
    return found;
}

static void matroska_queue_free(PacketList *q)
{
    uint64_t empty;
    av_assert0(vive_mkv_queue_clear((uintptr_t)q->head, &empty));
    q->head = q->tail = (void *)(uintptr_t)empty;
}
#endif
