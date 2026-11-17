/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "packet_abi.h"
#include <packet_names.h>

#if FF_API_INIT_PACKET
void av_init_packet(AVPacket *pkt)
{
    uint64_t result;
    PA_CALL(defaults, PA_WORD(pkt), 1, &result);
}
#endif
AVPacket *av_packet_alloc(void)
{
    uint64_t packet;
    PA_CALL(alloc, &packet);
    return pa_packet(packet);
}
AVPacket *av_packet_clone(const AVPacket *src)
{
    uint64_t packet;
    PA_CALL(clone, PA_WORD(src), &packet);
    return pa_packet(packet);
}
void av_packet_free(AVPacket **holder)
{
    uint64_t result;
    PA_CALL(free, PA_WORD(holder), &result);
}
void av_packet_unref(AVPacket *pkt)
{
    uint64_t result;
    PA_CALL(unref, PA_WORD(pkt), &result);
}
int av_new_packet(AVPacket *pkt, int size)
{
    uint64_t status;
    PA_CALL(new, PA_WORD(pkt), PA_SIGN(size), &status);
    return (int)status;
}
void av_shrink_packet(AVPacket *pkt, int size)
{
    uint64_t result;
    PA_CALL(shrink, PA_WORD(pkt), PA_SIGN(size), &result);
}
int av_grow_packet(AVPacket *pkt, int amount)
{
    uint64_t status;
    PA_CALL(grow, PA_WORD(pkt), PA_SIGN(amount), &status);
    return (int)status;
}
int av_packet_from_data(AVPacket *pkt, uint8_t *data, int size)
{
    uint64_t status;
    PA_CALL(from_data, PA_WORD(pkt), PA_WORD(data), PA_SIGN(size), &status);
    return (int)status;
}
int av_packet_copy_props(AVPacket *dst, const AVPacket *src)
{
    uint64_t status;
    PA_CALL(properties, PA_WORD(dst), PA_WORD(src), &status);
    return (int)status;
}
int av_packet_ref(AVPacket *dst, const AVPacket *src)
{
    uint64_t status;
    PA_CALL(ref, PA_WORD(dst), PA_WORD(src), &status);
    return (int)status;
}
void av_packet_move_ref(AVPacket *dst, AVPacket *src)
{
    uint64_t result;
    PA_CALL(move, PA_WORD(dst), PA_WORD(src), &result);
}
int av_packet_make_refcounted(AVPacket *pkt)
{
    uint64_t status;
    PA_CALL(own, PA_WORD(pkt), 0, &status);
    return (int)status;
}
int av_packet_make_writable(AVPacket *pkt)
{
    uint64_t status;
    PA_CALL(own, PA_WORD(pkt), 1, &status);
    return (int)status;
}
void av_packet_rescale_ts(AVPacket *pkt, AVRational src, AVRational dst)
{
    const AVRational bases[] = {src, dst};
    uint64_t result;
    PA_CALL(rescale, PA_WORD(pkt), PA_WORD(bases), &result);
}

const char *av_packet_side_data_name(enum AVPacketSideDataType type)
{
    uint64_t index;
    return vive_packet_name_index((unsigned)type, FF_ARRAY_ELEMS(vive_packet_names), &index)
           ? vive_packet_names[index] : NULL;
}
const AVPacketSideData *av_packet_side_data_get(const AVPacketSideData *table, int count,
                                                enum AVPacketSideDataType kind)
{
    uint64_t entry, data, length;
    PA_CALL(side_lookup, PA_WORD(table), PA_SIGN(count), (unsigned)kind, &entry, &data, &length);
    return pa_side(entry);
}
AVPacketSideData *av_packet_side_data_add(AVPacketSideData **table, int *count,
                                          enum AVPacketSideDataType kind, void *data, size_t length, int flags)
{
    uint64_t entry, status;
    PA_CALL(side_add, PA_WORD(table), PA_WORD(count), (unsigned)kind, PA_WORD(data), length, INT_MAX, &entry, &status);
    return pa_side(entry);
}
AVPacketSideData *av_packet_side_data_new(AVPacketSideData **table, int *count,
                                          enum AVPacketSideDataType kind, size_t length, int flags)
{
    uint64_t entry, data;
    PA_CALL(side_new, PA_WORD(table), PA_WORD(count), (unsigned)kind, length, INT_MAX, 0, &entry, &data);
    return pa_side(entry);
}
void av_packet_side_data_remove(AVPacketSideData *table, int *count, enum AVPacketSideDataType kind)
{
    uint64_t result;
    PA_CALL(side_remove, PA_WORD(table), PA_WORD(count), PA_SIGN(*count), (unsigned)kind, &result);
}
void av_packet_side_data_free(AVPacketSideData **table, int *count)
{
    uint64_t result;
    PA_CALL(side_free, PA_WORD(table), PA_WORD(count), &result);
}
int av_packet_add_side_data(AVPacket *pkt, enum AVPacketSideDataType kind, uint8_t *data, size_t size)
{
    uint64_t entry, status;
    PA_CALL(side_add, PA_WORD(&pkt->side_data), PA_WORD(&pkt->side_data_elems), (unsigned)kind,
            PA_WORD(data), size, AV_PKT_DATA_NB, &entry, &status);
    return (int)status;
}
uint8_t *av_packet_new_side_data(AVPacket *pkt, enum AVPacketSideDataType kind, size_t size)
{
    uint64_t entry, data;
    PA_CALL(side_new, PA_WORD(&pkt->side_data), PA_WORD(&pkt->side_data_elems), (unsigned)kind,
            size, AV_PKT_DATA_NB, 1, &entry, &data);
    return PA_PTR(uint8_t, data);
}
uint8_t *av_packet_get_side_data(const AVPacket *pkt, enum AVPacketSideDataType kind, size_t *size)
{
    uint64_t entry, data, length;
    PA_CALL(side_lookup, PA_WORD(pkt->side_data), PA_SIGN(pkt->side_data_elems), (unsigned)kind, &entry, &data, &length);
    if (size) *size = length;
    return PA_PTR(uint8_t, data);
}
void av_packet_free_side_data(AVPacket *pkt)
{ av_packet_side_data_free(&pkt->side_data, &pkt->side_data_elems); }
int av_packet_shrink_side_data(AVPacket *pkt, enum AVPacketSideDataType kind, size_t size)
{
    uint64_t status;
    PA_CALL(side_shrink, PA_WORD(pkt->side_data), PA_SIGN(pkt->side_data_elems), (unsigned)kind, size, &status);
    return (int)status;
}
int ff_side_data_set_prft(AVPacket *pkt, int64_t timestamp)
{
    uint64_t status;
    PA_CALL(prft, PA_WORD(pkt), PA_SIGN(timestamp), &status);
    return (int)status;
}
uint8_t *av_packet_pack_dictionary(AVDictionary *dict, size_t *size)
{
    uint64_t data, length;
    PA_CALL(pack, PA_WORD(dict), &data, &length);
    *size = length;
    return PA_PTR(uint8_t, data);
}
int av_packet_unpack_dictionary(const uint8_t *data, size_t length, AVDictionary **dict)
{
    uint64_t status;
    PA_CALL(unpack, data, data ? length : 0, PA_WORD(dict), &status);
    return (int)status;
}

int avpriv_packet_list_put(PacketList *list, AVPacket *pkt, int (*copy)(AVPacket *, const AVPacket *), int flags)
{
    uint64_t status;
    PA_CALL(list_put, PA_WORD(list), PA_WORD(pkt), PA_WORD(copy), (unsigned)flags, &status);
    return (int)status;
}
int avpriv_packet_list_get(PacketList *list, AVPacket *pkt)
{
    uint64_t status;
    PA_CALL(list_get, PA_WORD(list), PA_WORD(pkt), &status);
    return (int)status;
}
void avpriv_packet_list_free(PacketList *list)
{
    uint64_t result;
    PA_CALL(list_free, PA_WORD(list), &result);
}
static void *pa_fifo_alloc(void *opaque) { return av_packet_alloc(); }
static void pa_fifo_reset(void *opaque, void *obj) { av_packet_unref(obj); }
static void pa_fifo_free(void *opaque, void *obj) { AVPacket *pkt = obj; av_packet_free(&pkt); }
static int pa_fifo_transfer(void *opaque, void *dst, void *src, unsigned flags)
{
    uint64_t status;
    PA_CALL(fifo_transfer, PA_WORD(dst), PA_WORD(src), flags, &status);
    return (int)status;
}
AVContainerFifo *av_container_fifo_alloc_avpacket(unsigned flags)
{
    return av_container_fifo_alloc(NULL, pa_fifo_alloc, pa_fifo_reset, pa_fifo_free, pa_fifo_transfer, 0);
}
