/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVPACKET_ABI_H
#define VIVE_AVPACKET_ABI_H
#include <vive_packet.h>
#include <packet_fields.h>

#define PA_WORD(pointer) ((uint64_t)(uintptr_t)(pointer))
#define PA_SIGN(value) ((uint64_t)(int64_t)(value))
#define PA_PTR(type, word) ((type *)(uintptr_t)(word))
#define PA_CALL(name, ...) av_assert0(vive_packet_##name(__VA_ARGS__))
static inline AVPacket *pa_packet(uint64_t p) { return PA_PTR(AVPacket, p); }
static inline AVBufferRef *pa_buffer(uint64_t p) { return PA_PTR(AVBufferRef, p); }
static inline AVPacketSideData *pa_side(uint64_t p) { return PA_PTR(AVPacketSideData, p); }
static inline PacketList *pa_list(uint64_t p) { return PA_PTR(PacketList, p); }
static inline PacketListEntry *pa_entry(uint64_t p) { return PA_PTR(PacketListEntry, p); }

bool ff_vive_pa_limits(uint64_t *padding, uint64_t *maximum)
{ *padding = AV_INPUT_BUFFER_PADDING_SIZE; *maximum = SIZE_MAX; return true; }
bool ff_vive_pa_error(uint64_t kind, uint64_t *out)
{
    static const int errors[] = {
        AVERROR(ENOMEM), AVERROR(EINVAL), AVERROR(ERANGE), AVERROR(ENOENT), AVERROR(EAGAIN), AVERROR_INVALIDDATA
    };
    *out = PA_SIGN(errors[kind]);
    return true;
}
bool ff_vive_pa_alloc(uint64_t size, uint64_t *ptr) { *ptr = PA_WORD(av_malloc(size)); return true; }
bool ff_vive_pa_dispose(uint64_t ptr) { av_free(PA_PTR(void, ptr)); return true; }
bool ff_vive_pa_take_ptr(uint64_t slot, uint64_t *raw)
{
    void *p, *nil = NULL;
    memcpy(&p, PA_PTR(void, slot), sizeof(p));
    memcpy(PA_PTR(void, slot), &nil, sizeof(nil));
    *raw = PA_WORD(p);
    return true;
}
bool ff_vive_pa_byte_copy(uint64_t dst, uint64_t src, uint64_t size)
{
    uint64_t written;
    return vive_packet_copy_bytes(PA_PTR(const uint8_t, src), size, PA_PTR(uint8_t, dst), size, &written);
}
bool ff_vive_pa_zero(uint64_t ptr, uint64_t size)
{
    uint64_t written;
    return vive_packet_zero_bytes(PA_PTR(uint8_t, ptr), size, &written);
}

bool ff_vive_pa_shell(uint64_t *raw) { *raw = PA_WORD(av_malloc(sizeof(AVPacket))); return true; }
bool ff_vive_pa_clear(uint64_t raw) { return ff_vive_pa_zero(raw, sizeof(AVPacket)); }
bool ff_vive_pa_init(uint64_t raw, uint64_t stamp, uint64_t pos, uint64_t denominator)
{
    AVPacket *pkt = pa_packet(raw);
#define ZERO(field) pkt->field = 0;
#define STAMP(field) pkt->field = (int64_t)stamp;
#define POSITION(field) pkt->field = (int64_t)pos;
#define RATIONAL(field) pkt->field = (AVRational){0, (int)denominator};
    PACKET_ZERO(ZERO) PACKET_STAMP(STAMP) PACKET_POSITION(POSITION) PACKET_RATIONAL(RATIONAL)
#undef ZERO
#undef STAMP
#undef POSITION
#undef RATIONAL
    return true;
}
bool ff_vive_pa_transfer(uint64_t dst, uint64_t src)
{ *pa_packet(dst) = *pa_packet(src); return true; }
bool ff_vive_pa_copy_properties(uint64_t d, uint64_t s)
{
    AVPacket *dst = pa_packet(d), *src = pa_packet(s);
#define COPY(field) dst->field = src->field;
#define EMPTY(field) dst->field = 0;
    PACKET_PROPERTIES(COPY) PACKET_EMPTY_PROPERTIES(EMPTY)
#undef COPY
#undef EMPTY
    return true;
}
bool ff_vive_pa_shape(uint64_t raw, uint64_t *ref, uint64_t *data, uint64_t *size)
{
    AVPacket *p = pa_packet(raw);
    *ref = PA_WORD(p->buf); *data = PA_WORD(p->data); *size = PA_SIGN(p->size);
    return true;
}
bool ff_vive_pa_set_buffer(uint64_t pkt, uint64_t ref) { pa_packet(pkt)->buf = pa_buffer(ref); return true; }
bool ff_vive_pa_set_data(uint64_t pkt, uint64_t data) { pa_packet(pkt)->data = PA_PTR(uint8_t, data); return true; }
bool ff_vive_pa_set_size(uint64_t pkt, uint64_t size) { pa_packet(pkt)->size = (int)size; return true; }
bool ff_vive_pa_store(uint64_t raw, uint64_t ref, uint64_t data, uint64_t size)
{
    AVPacket *p = pa_packet(raw);
    p->buf = pa_buffer(ref); p->data = PA_PTR(uint8_t, data); p->size = (int)size;
    return true;
}
bool ff_vive_pa_buffer_view(uint64_t ref, uint64_t *data, uint64_t *size)
{ *data = PA_WORD(pa_buffer(ref)->data); *size = pa_buffer(ref)->size; return true; }
bool ff_vive_pa_drop_buffer(uint64_t pkt) { av_buffer_unref(&pa_packet(pkt)->buf); return true; }
bool ff_vive_pa_drop_opaque(uint64_t pkt) { av_buffer_unref(&pa_packet(pkt)->opaque_ref); return true; }
bool ff_vive_pa_get_opaque(uint64_t dst, uint64_t src, uint64_t *status)
{ *status = PA_SIGN(av_buffer_replace(&pa_packet(dst)->opaque_ref, pa_packet(src)->opaque_ref)); return true; }
bool ff_vive_pa_ref_buffer(uint64_t ref, uint64_t *held)
{ *held = PA_WORD(av_buffer_ref(pa_buffer(ref))); return true; }
bool ff_vive_pa_writable(uint64_t ref, uint64_t *yes)
{ *yes = av_buffer_is_writable(pa_buffer(ref)); return true; }
bool ff_vive_pa_buffer_alloc(uint64_t size, uint64_t *ref)
{ *ref = PA_WORD(av_buffer_alloc(size)); return true; }
bool ff_vive_pa_buffer_new(uint64_t size, uint64_t *ref, uint64_t *status)
{
    AVBufferRef *buffer = NULL;
    *status = PA_SIGN(av_buffer_realloc(&buffer, size));
    *ref = PA_WORD(buffer);
    return true;
}
bool ff_vive_pa_buffer_resize(uint64_t pkt, uint64_t size, uint64_t *status)
{ *status = PA_SIGN(av_buffer_realloc(&pa_packet(pkt)->buf, size)); return true; }
bool ff_vive_pa_buffer_adopt(uint64_t data, uint64_t size, uint64_t *ref)
{ *ref = PA_WORD(av_buffer_create(PA_PTR(uint8_t, data), size, av_buffer_default_free, NULL, 0)); return true; }

bool ff_vive_pa_side_slots(uint64_t pkt, uint64_t *slots, uint64_t *counter)
{ *slots = PA_WORD(&pa_packet(pkt)->side_data); *counter = PA_WORD(&pa_packet(pkt)->side_data_elems); return true; }
bool ff_vive_pa_side_state(uint64_t slots, uint64_t counter, uint64_t *table, uint64_t *count)
{ *table = PA_WORD(*PA_PTR(AVPacketSideData *, slots)); *count = PA_SIGN(*PA_PTR(int, counter)); return true; }
bool ff_vive_pa_side_set_count(uint64_t counter, uint64_t count)
{ *PA_PTR(int, counter) = (int)count; return true; }
bool ff_vive_pa_side_view(uint64_t table, uint64_t i, uint64_t *entry, uint64_t *kind, uint64_t *data, uint64_t *size)
{
    AVPacketSideData *sd = &pa_side(table)[i];
    *entry = PA_WORD(sd); *kind = (unsigned)sd->type; *data = PA_WORD(sd->data); *size = sd->size;
    return true;
}
bool ff_vive_pa_side_write(uint64_t entry, uint64_t kind, uint64_t data, uint64_t size)
{
    AVPacketSideData *sd = pa_side(entry);
    sd->type = (enum AVPacketSideDataType)kind; sd->data = PA_PTR(uint8_t, data); sd->size = size;
    return true;
}
bool ff_vive_pa_side_size(uint64_t entry, uint64_t size) { pa_side(entry)->size = size; return true; }
bool ff_vive_pa_side_move(uint64_t table, uint64_t dst, uint64_t src)
{ pa_side(table)[dst] = pa_side(table)[src]; return true; }
bool ff_vive_pa_side_grow(uint64_t slots, uint64_t count, uint64_t *entry)
{
    AVPacketSideData **slot = PA_PTR(AVPacketSideData *, slots);
    AVPacketSideData *next = av_realloc_array(*slot, count + 1, sizeof(**slot));
    *entry = 0;
    if (next) { *slot = next; *entry = PA_WORD(&next[count]); }
    return true;
}
bool ff_vive_pa_side_limit(uint64_t *count) { *count = AV_PKT_DATA_NB; return true; }
bool ff_vive_pa_prft_info(uint64_t *kind, uint64_t *size)
{ *kind = AV_PKT_DATA_PRFT; *size = sizeof(AVProducerReferenceTime); return true; }
bool ff_vive_pa_prft_store(uint64_t data, uint64_t time, uint64_t flags)
{
    AVProducerReferenceTime *prft = PA_PTR(AVProducerReferenceTime, data);
    prft->wallclock = (int64_t)time;
    prft->flags = (int)flags;
    return true;
}
bool ff_vive_pa_timestamps(uint64_t pkt, uint64_t *pts, uint64_t *dts, uint64_t *duration)
{ *pts = pa_packet(pkt)->pts; *dts = pa_packet(pkt)->dts; *duration = pa_packet(pkt)->duration; return true; }
bool ff_vive_pa_timebase(uint64_t value, uint64_t scaling, uint64_t *out)
{
    const AVRational *bases = PA_PTR(const AVRational, scaling);
    *out = av_rescale_q((int64_t)value, bases[0], bases[1]);
    return true;
}
bool ff_vive_pa_set_times(uint64_t raw, uint64_t pts, uint64_t dts, uint64_t duration)
{ AVPacket *p = pa_packet(raw); p->pts = (int64_t)pts; p->dts = (int64_t)dts; p->duration = (int64_t)duration; return true; }
bool ff_vive_pa_dict_next(uint64_t dict, uint64_t after, uint64_t *entry, uint64_t *key,
                          uint64_t *kl, uint64_t *value, uint64_t *vl)
{
    const AVDictionaryEntry *e = av_dict_iterate(PA_PTR(const AVDictionary, dict), PA_PTR(const AVDictionaryEntry, after));
    *entry = PA_WORD(e);
    *key = e ? PA_WORD(e->key) : 0; *kl = e ? strlen(e->key) + 1 : 0;
    *value = e ? PA_WORD(e->value) : 0; *vl = e ? strlen(e->value) + 1 : 0;
    return true;
}
bool ff_vive_pa_dict_set(uint64_t dict, const uint8_t *data, size_t extent, uint64_t key, uint64_t value, uint64_t *status)
{
    *status = PA_SIGN(av_dict_set(PA_PTR(AVDictionary *, dict), (const char *)data + key, (const char *)data + value, 0));
    return true;
}
bool ff_vive_pa_list_state(uint64_t list, uint64_t *head, uint64_t *tail)
{ *head = PA_WORD(pa_list(list)->head); *tail = PA_WORD(pa_list(list)->tail); return true; }
bool ff_vive_pa_head(uint64_t list, uint64_t node) { pa_list(list)->head = pa_entry(node); return true; }
bool ff_vive_pa_tail(uint64_t list, uint64_t node) { pa_list(list)->tail = pa_entry(node); return true; }
bool ff_vive_pa_entry_new(uint64_t *out) { *out = PA_WORD(av_malloc(sizeof(PacketListEntry))); return true; }
bool ff_vive_pa_entry_parts(uint64_t node, uint64_t *next, uint64_t *packet)
{ *next = PA_WORD(pa_entry(node)->next); *packet = PA_WORD(&pa_entry(node)->pkt); return true; }
bool ff_vive_pa_link(uint64_t node, uint64_t next) { pa_entry(node)->next = pa_entry(next); return true; }
bool ff_vive_pa_call_copy(uint64_t callback, uint64_t dst, uint64_t src, uint64_t *status)
{
    int (*copy)(AVPacket *, const AVPacket *) = (int (*)(AVPacket *, const AVPacket *))(uintptr_t)callback;
    *status = PA_SIGN(copy(pa_packet(dst), pa_packet(src)));
    return true;
}
#endif
