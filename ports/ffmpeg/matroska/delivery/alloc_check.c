/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavcodec/packet_internal.h"
#include "libavutil/mem.h"
#include "config.h"
#if CONFIG_LIBVIVE_MKV_BLOCKS
#include "mkv_delivery.h"
#endif

static int put(PacketList *q, AVPacket *pkt)
{
#if CONFIG_LIBVIVE_MKV_BLOCKS
    uint64_t first, last, status;
    if (!vive_mkv_queue_push((uintptr_t)q->head, (uintptr_t)q->tail, (uintptr_t)pkt,
                             AVERROR(ENOMEM), &first, &last, &status)) return AVERROR_BUG;
    q->head = (void *)(uintptr_t)first;
    q->tail = (void *)(uintptr_t)last;
    return (int64_t)status;
#else
    return avpriv_packet_list_put(q, pkt, NULL, 0);
#endif
}

int main(void)
{
    uint8_t source[8192];
    AVPacket *p = av_packet_alloc();
    PacketList q = {0};
    PacketListEntry *first;
    /* Resolve the registered demuxer in the same linked libraries as ffprobe. */
    if (!p || !av_find_input_format("matroska")) return 1;
    memset(source, 0x6c, sizeof(source));
    if (av_new_packet(p, 1) < 0 || put(&q, p) < 0) return 1;
    first = q.head;
    p->data = source;
    p->size = sizeof(source);
    p->pts = 29;
    for (int stage = 0; stage < 2; ++stage) {
        /* The second limit permits a queue node but rejects the payload copy. */
        av_max_alloc(stage ? sizeof(PacketListEntry) + 16 : 1);
        int ret = put(&q, p);
        av_max_alloc(SIZE_MAX);
        if (ret != AVERROR(ENOMEM) || p->buf || p->data != source || p->size != sizeof(source) ||
            p->pts != 29 || q.head != first || q.tail != first || first->next) return 1;
    }
    if (put(&q, p) || p->buf || p->data || p->size || q.tail == first || first->next != q.tail)
        return 1;
    memset(source, 0xff, sizeof(source));
    if (!q.tail->pkt.buf || q.tail->pkt.data[0] != 0x6c ||
        q.tail->pkt.data[sizeof(source) - 1] != 0x6c || q.tail->pkt.pts != 29) return 1;
    avpriv_packet_list_free(&q);
    av_packet_free(&p);
    puts("node failure retained source, copy failure retained source, success moved independent bytes");
    return 0;
}
