/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "hashenc_adapter.h"

/* AVPacket.buf owns refcounted payloads. For the other public AVPacket
 * representation the caller supplies the extent of its borrowed data. */
static inline int ff_vive_hash_slot(const AVPacket *pkt, int per_stream,
                                    unsigned streams, uint64_t *slot)
{
    size_t available = 0;
    if (pkt->data && pkt->buf) {
        uintptr_t data = (uintptr_t)pkt->data, base = (uintptr_t)pkt->buf->data;
        if (data >= base && data - base <= pkt->buf->size)
            available = pkt->buf->size - (data - base);
    } else if (pkt->data && pkt->size >= 0) {
        available = pkt->size;
    }
    return vive_hashenc_slot(per_stream, streams, pkt->stream_index, pkt->size,
                             available, slot) ? 0 : AVERROR_INVALIDDATA;
}
