/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtmp_packets.h>

typedef struct ViveRTMPPacket {
    URLContext *h;
    RTMPPacket *p, **history;
    int *capacity;
} ViveRTMPPacket;
#define CHUNK_JOB ((ViveRTMPPacket *)(uintptr_t)ref)
#define CHUNK_PREV(channel) ((*CHUNK_JOB->history) + (channel))

bool ff_vive_rtmppkt_grow(uint64_t ref, uint64_t count, uint64_t *status)
{
    ViveRTMPPacket *q = CHUNK_JOB;
    RTMPPacket *entries = av_realloc_array(*q->history, count, sizeof(*entries));
    *status = AVERROR(ENOMEM);
    if (entries) {
        memset(entries + *q->capacity, 0, (count - *q->capacity) * sizeof(*entries));
        *q->history = entries;
        *q->capacity = count;
        *status = 0;
    }
    return true;
}
bool ff_vive_rtmppkt_capacity(uint64_t ref, uint64_t *count)
{
    *count = *CHUNK_JOB->capacity;
    return true;
}
bool ff_vive_rtmppkt_history(uint64_t ref, uint64_t channel, uint64_t *known, uint64_t *kind, uint64_t *size,
                             uint64_t *stamp, uint64_t *field, uint64_t *stream, uint64_t *read_count, uint64_t *offset)
{
    RTMPPacket *p = CHUNK_PREV(channel);
    *known = p->channel_id;
    *kind = p->type;
    *size = p->size;
    *stamp = p->timestamp;
    *field = p->ts_field;
    *stream = p->extra;
    *read_count = p->read;
    *offset = p->offset;
    return true;
}
bool ff_vive_rtmppkt_save(uint64_t ref, uint64_t channel, uint64_t kind, uint64_t size,
                          uint64_t stamp, uint64_t field, uint64_t stream)
{
    RTMPPacket *p = CHUNK_PREV(channel);
    p->channel_id = channel;
    p->type = kind;
    p->size = size;
    p->timestamp = stamp;
    p->ts_field = field;
    p->extra = stream;
    return true;
}
bool ff_vive_rtmppkt_field(uint64_t ref, uint64_t field)
{
    CHUNK_JOB->p->ts_field = field;
    return true;
}
bool ff_vive_rtmppkt_allocate(uint64_t ref, uint64_t size, uint64_t *status)
{
    CHUNK_JOB->p->data = av_realloc(NULL, size);
    *status = CHUNK_JOB->p->data ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_rtmppkt_set(uint64_t ref, uint64_t channel, uint64_t kind, uint64_t stamp, uint64_t size)
{
    RTMPPacket *p = CHUNK_JOB->p;
    p->channel_id = channel;
    p->type = kind;
    p->timestamp = stamp;
    p->size = size;
    p->extra = p->ts_field = 0;
    return true;
}
void ff_rtmp_packet_destroy(RTMPPacket *p)
{
    if (p) {
        av_freep(&p->data);
        p->size = 0;
    }
}
bool ff_vive_rtmppkt_destroy(uint64_t ref, uint64_t history, uint64_t channel)
{
    ff_rtmp_packet_destroy(history ? CHUNK_PREV(channel) : CHUNK_JOB->p);
    return true;
}
bool ff_vive_rtmppkt_cursor(uint64_t ref, uint64_t stream, uint64_t count, uint64_t offset)
{
    RTMPPacket *p = CHUNK_JOB->p;
    p->extra = stream;
    p->read = count;
    p->offset = offset;
    return true;
}
bool ff_vive_rtmppkt_resume(uint64_t ref, uint64_t channel)
{
    RTMPPacket *prev = CHUNK_PREV(channel);
    *CHUNK_JOB->p = *prev;
    prev->data = NULL;
    return true;
}
bool ff_vive_rtmppkt_park(uint64_t ref, uint64_t channel)
{
    RTMPPacket *p = CHUNK_JOB->p, *prev = CHUNK_PREV(channel);
    prev->data = p->data;
    prev->read = p->read;
    prev->offset = p->offset;
    p->data = NULL;
    return true;
}
bool ff_vive_rtmppkt_mark(uint64_t ref, uint64_t channel, uint64_t read_count)
{
    CHUNK_PREV(channel)->read = read_count;
    return true;
}
bool ff_vive_rtmppkt_mismatch(uint64_t ref, uint64_t size, uint64_t prev)
{
    av_log(CHUNK_JOB->h, AV_LOG_ERROR, "RTMP packet size mismatch %d != %d\n", (int)size, (int)prev);
    return true;
}
bool ff_vive_rtmppkt_read_header(uint64_t ref, uint8_t *data, size_t cap, uint64_t len,
                                 uint64_t complete, uint64_t *status)
{
    *status = complete ? ffurl_read_complete(CHUNK_JOB->h, data, len) : ffurl_read(CHUNK_JOB->h, data, len);
    return true;
}
bool ff_vive_rtmppkt_read_data(uint64_t ref, uint64_t offset, uint64_t size, uint64_t *status)
{
    uint8_t *data = CHUNK_JOB->p->data;
    *status = ffurl_read_complete(CHUNK_JOB->h, offset ? data + offset : data, size);
    return true;
}
bool ff_vive_rtmppkt_write_header(uint64_t ref, const uint8_t *data, size_t size, uint64_t *status)
{
    *status = ffurl_write(CHUNK_JOB->h, data, size);
    return true;
}
bool ff_vive_rtmppkt_write_data(uint64_t ref, uint64_t offset, uint64_t size, uint64_t *status)
{
    *status = ffurl_write(CHUNK_JOB->h, CHUNK_JOB->p->data + offset, size);
    return true;
}
int ff_rtmp_check_alloc_array(RTMPPacket **prev, int *cap, int channel)
{
    ViveRTMPPacket q = { .history = prev, .capacity = cap };
    uint64_t status;
    return vive_rtmp_packet_reserve((uintptr_t)&q, channel, *cap, &status) ? (int)status : AVERROR_BUG;
}
int ff_rtmp_packet_create(RTMPPacket *p, int channel, RTMPPacketType type, int timestamp, int size)
{
    ViveRTMPPacket q = { .p = p };
    uint64_t status;
    return vive_rtmp_packet_new((uintptr_t)&q, channel, type, (uint32_t)timestamp, size, &status) ? (int)status : AVERROR_BUG;
}
static int vive_read_rtmp_chunks(URLContext *h, RTMPPacket *p, int chunk, RTMPPacket **prev, int *cap,
                                 int provided, uint8_t first)
{
    ViveRTMPPacket q = { h, p, prev, cap };
    uint8_t hdr[4];
    uint64_t status;
    return vive_rtmp_packet_read((uintptr_t)&q, hdr, sizeof(hdr), provided, first, chunk, AVERROR(EAGAIN),
                                 AVERROR(EIO), AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_BUG;
}
int ff_rtmp_packet_read(URLContext *h, RTMPPacket *p, int chunk, RTMPPacket **prev, int *cap)
{
    return vive_read_rtmp_chunks(h, p, chunk, prev, cap, 0, 0);
}
int ff_rtmp_packet_read_internal(URLContext *h, RTMPPacket *p, int chunk, RTMPPacket **prev, int *cap, uint8_t first)
{
    return vive_read_rtmp_chunks(h, p, chunk, prev, cap, 1, first);
}
int ff_rtmp_packet_write(URLContext *h, RTMPPacket *p, int chunk, RTMPPacket **prev, int *cap)
{
    ViveRTMPPacket q = { h, p, prev, cap };
    uint8_t hdr[3 + 11 + 4];
    uint64_t status;
    return vive_rtmp_packet_write((uintptr_t)&q, hdr, sizeof(hdr), p->channel_id, p->type, p->size,
                                  p->timestamp, p->extra, *cap, chunk, &status) ? (int)status : AVERROR_BUG;
}
