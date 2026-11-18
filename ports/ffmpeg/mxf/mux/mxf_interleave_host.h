/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVPacket *mux_avpacket(uint64_t value) { return (AVPacket *)(uintptr_t)value; }
static PacketListEntry *mux_item(uint64_t value) { return (PacketListEntry *)(uintptr_t)value; }
bool ff_vive_mxf_mux_queued(uint64_t ctx,uint64_t i,uint64_t *last)
{ *last=(uintptr_t)ffstream(mux_format(ctx)->streams[i])->last_in_packet_buffer; return true; }
bool ff_vive_mxf_mux_set_last(uint64_t ctx,uint64_t i,uint64_t item)
{ ffstream(mux_format(ctx)->streams[i])->last_in_packet_buffer=mux_item(item); return true; }
bool ff_vive_mxf_mux_head(uint64_t ctx,uint64_t *first)
{ *first=(uintptr_t)ffformatcontext(mux_format(ctx))->packet_buffer.head; return true; }
bool ff_vive_mxf_mux_node(uint64_t item,uint64_t *stream,uint64_t *next)
{ PacketListEntry *n=mux_item(item); *stream=n->pkt.stream_index; *next=(uintptr_t)n->next; return true; }
bool ff_vive_mxf_mux_discard(uint64_t item)
{ PacketListEntry *n=mux_item(item); av_packet_unref(&n->pkt); av_free(n); return true; }
bool ff_vive_mxf_mux_truncate_queue(uint64_t ctx,uint64_t last)
{
    if (last) mux_item(last)->next=NULL;
    else {
        FFFormatContext *si=ffformatcontext(mux_format(ctx));
        si->packet_buffer.head=NULL; si->packet_buffer.tail=NULL;
    }
    return true;
}
bool ff_vive_mxf_mux_pop(uint64_t ctx,uint64_t packet)
{
    AVFormatContext *s=mux_format(ctx); AVPacket *pkt=mux_avpacket(packet);
    avpriv_packet_list_get(&ffformatcontext(s)->packet_buffer,pkt);
    av_log(s,AV_LOG_TRACE,"out st:%d dts:%"PRId64"\n",pkt->stream_index,pkt->dts);
    return true;
}
bool ff_vive_mxf_mux_sequence(uint64_t ctx,uint64_t packet,uint64_t *sequence)
{ *sequence=mux_stream(ctx,mux_avpacket(packet)->stream_index)->pkt_cnt; return true; }
bool ff_vive_mxf_mux_stamp(uint64_t ctx,uint64_t packet,uint64_t timestamp,uint64_t next)
{
    AVPacket *p=mux_avpacket(packet); p->pts=p->dts=timestamp;
    mux_stream(ctx,p->stream_index)->pkt_cnt=next;
    return true;
}
bool ff_vive_mxf_mux_enqueue(uint64_t ctx,uint64_t packet,uint64_t *status)
{ *status=ff_interleave_add_packet(mux_format(ctx),mux_avpacket(packet),mxf_compare_timestamps); return true; }
bool ff_vive_mxf_mux_release(uint64_t ctx,uint64_t type)
{
    MXFContext *m=mux_state(ctx);
    switch (type) {
    case 0: av_freep(&m->index_entries); break;
    case 1: av_freep(&m->body_partition_offset); break;
    case 2: av_freep(&m->timecode_track); break;
    }
    return true;
}
static int mux_compare(AVFormatContext *s,const AVPacket *next,const AVPacket *pkt)
{
    uint64_t yes;
    MXFStreamContext *a=s->streams[next->stream_index]->priv_data,*b=s->streams[pkt->stream_index]->priv_data;
    av_assert0(vive_mxf_mux_compare(next->dts,pkt->dts,a->order,b->order,&yes));
    return (int)yes;
}
static int mux_interleave(AVFormatContext *s,AVPacket *pkt,int flush,int has_packet)
{
    uint64_t status;
    av_assert0(vive_mxf_mux_interleave((uintptr_t)s,(uintptr_t)pkt,flush,has_packet,s->nb_streams,&status));
    return (int)status;
}
static void mux_deinit(AVFormatContext *s) { av_assert0(vive_mxf_mux_deinit((uintptr_t)s)); }
