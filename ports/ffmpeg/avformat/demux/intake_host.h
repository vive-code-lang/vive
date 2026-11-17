/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "intake_abi.h"

static int probe_codec(AVFormatContext *, AVStream *, const AVPacket *);

static AVFormatContext *di_context(uint64_t context) { return (AVFormatContext *)(uintptr_t)context; }
static AVPacket *di_packet(uint64_t packet) { return (AVPacket *)(uintptr_t)packet; }

bool ff_vive_di_init(uint64_t packet)
{
#if FF_API_INIT_PACKET
FF_DISABLE_DEPRECATION_WARNINGS
    AVPacket *pkt = di_packet(packet);
    pkt->data = NULL;
    pkt->size = 0;
    av_init_packet(pkt);
FF_ENABLE_DEPRECATION_WARNINGS
#else
    av_packet_unref(di_packet(packet));
#endif
    return true;
}

bool ff_vive_di_packet(uint64_t packet, uint64_t *index, uint64_t *flags, uint64_t *size)
{
    const AVPacket *p = di_packet(packet);
    *index = p->stream_index;
    *flags = p->flags;
    *size = p->size;
    return true;
}

bool ff_vive_di_valid(uint64_t context, uint64_t index)
{
    av_assert0((unsigned)index < di_context(context)->nb_streams && "Invalid stream index.\n");
    return true;
}

bool ff_vive_di_flags(uint64_t context, uint64_t *flags)
{
    *flags = di_context(context)->flags;
    return true;
}

bool ff_vive_di_corrupt(uint64_t context, uint64_t packet, uint64_t discard)
{
    const AVPacket *p = di_packet(packet);
    av_log(di_context(context), AV_LOG_WARNING, "Packet corrupt (stream = %d, dts = %s)%s.\n",
           p->stream_index, av_ts2str(p->dts), discard ? ", dropping it" : "");
    return true;
}

bool ff_vive_di_release(uint64_t packet)
{
    av_packet_unref(di_packet(packet));
    return true;
}

bool ff_vive_di_retain(uint64_t packet, uint64_t *status)
{
    *status = av_packet_make_refcounted(di_packet(packet));
    return true;
}

bool ff_vive_di_probing(uint64_t stream, uint64_t *request, uint64_t *remaining)
{
    const FFStream *sti = cffstream((AVStream *)(uintptr_t)stream);
    *request = sti->request_probe;
    *remaining = sti->probe_packets;
    return true;
}

bool ff_vive_di_probe(uint64_t context, uint64_t stream, uint64_t packet, uint64_t *status)
{
    *status = probe_codec(di_context(context), (AVStream *)(uintptr_t)stream, di_packet(packet));
    return true;
}

bool ff_vive_di_finished(uint64_t stream)
{
    av_assert0(cffstream((AVStream *)(uintptr_t)stream)->request_probe <= 0);
    return true;
}

bool ff_vive_di_head(uint64_t context, uint64_t *packet)
{
    const PacketListEntry *entry = ff_fc_internal(di_context(context))->raw_packet_buffer.head;
    *packet = entry ? (uintptr_t)&entry->pkt : 0;
    return true;
}

bool ff_vive_di_tail(uint64_t context, uint64_t *packet)
{
    *packet = (uintptr_t)&ff_fc_internal(di_context(context))->raw_packet_buffer.tail->pkt;
    return true;
}

bool ff_vive_di_put(uint64_t context, uint64_t packet, uint64_t *status)
{
    *status = avpriv_packet_list_put(&ff_fc_internal(di_context(context))->raw_packet_buffer,
                                    di_packet(packet), NULL, 0);
    return true;
}

bool ff_vive_di_take(uint64_t context, uint64_t packet)
{
    avpriv_packet_list_get(&ff_fc_internal(di_context(context))->raw_packet_buffer, di_packet(packet));
    return true;
}

bool ff_vive_di_budget(uint64_t context, uint64_t *buffered, uint64_t *budget)
{
    AVFormatContext *s = di_context(context);
    *buffered = ff_fc_internal(s)->raw_packet_buffer_size;
    *budget = s->probesize;
    return true;
}

bool ff_vive_di_adjust(uint64_t context, uint64_t delta)
{
    ff_fc_internal(di_context(context))->raw_packet_buffer_size += (int64_t)delta;
    return true;
}

bool ff_vive_di_read(uint64_t context, uint64_t packet, uint64_t *status)
{
    AVFormatContext *s = di_context(context);
    *status = ffifmt(s->iformat)->read_packet(s, di_packet(packet));
    return true;
}

bool ff_vive_di_errors(uint64_t *again, uint64_t *redo)
{
    *again = AVERROR(EAGAIN);
    *redo = FFERROR_REDO;
    return true;
}

int ff_buffer_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t err;
    bool ok = vive_demux_intake_buffer((uintptr_t)s, (uintptr_t)pkt, &err);
    av_assert0(ok);
    return (int)err;
}

int ff_read_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t err;
    bool ok = vive_demux_intake_read((uintptr_t)s, (uintptr_t)pkt, &err);
    av_assert0(ok);
    return (int)err;
}
