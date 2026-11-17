/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_mxf_mux_stream_kind(uint64_t ctx, uint64_t index, uint64_t *audio, uint64_t *data)
{
    AVCodecParameters *p = mux_format(ctx)->streams[index]->codecpar;
    *audio = p->codec_type == AVMEDIA_TYPE_AUDIO;
    *data = p->codec_type == AVMEDIA_TYPE_DATA || p->codec_id == AV_CODEC_ID_EIA_608;
    return true;
}
bool ff_vive_mxf_mux_timecode(uint64_t ctx, uint64_t frame, uint64_t *value)
{ *value = av_timecode_get_smpte_from_framenum(&mux_state(ctx)->tc,frame); return true; }
bool ff_vive_mxf_mux_stream_length(uint64_t ctx, uint64_t index, uint64_t *size)
{ *size = mux_stream(ctx,index)->frame_size; return true; }
bool ff_vive_mxf_mux_slice_origin(uint64_t ctx, uint64_t index, uint64_t offset)
{ mux_stream(ctx,index)->slice_offset=offset; return true; }

static void mux_edit_size(AVFormatContext *s)
{
    uint64_t size;
    av_assert0(vive_mxf_mux_edit_size((uintptr_t)s,s->nb_streams,IS_OPATOM(s),&size));
    ((MXFContext *)s->priv_data)->edit_unit_byte_count = size;
}
static void mux_d10(AVFormatContext *s, AVStream *st, AVPacket *pkt)
{
    MXFContext *m = s->priv_data;
    uint8_t group[8 * 4];
    av_assert0(vive_mxf_mux_d10((uintptr_t)s->pb,pkt->data,pkt->size+(size_t)AV_INPUT_BUFFER_PADDING_SIZE,
        group,sizeof(group),pkt->size,st->codecpar->block_align,st->codecpar->ch_layout.nb_channels,
        st->codecpar->codec_id==AV_CODEC_ID_PCM_S24LE ? 3 : 2,m->edit_units_count));
}
static void mux_system(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    av_assert0(vive_mxf_mux_system((uintptr_t)s,(uintptr_t)s->pb,s->nb_streams,m->essence_container_count,
        (uint32_t)(m->last_indexed_edit_unit + m->edit_units_count),m->content_package_rate));
}
static void mux_random_index(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    av_assert0(vive_mxf_mux_random_index((uintptr_t)s,(uintptr_t)s->pb,m->body_partitions_count,
        m->footer_partition_offset,m->edit_unit_byte_count,IS_OPATOM(s)));
}
