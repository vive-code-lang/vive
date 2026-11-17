/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_mxf_mux_stream_index(uint64_t ctx,uint64_t stream,uint64_t *reorder,uint64_t *slice,uint64_t *size)
{
    MXFStreamContext *sc=mux_stream(ctx,stream);
    *reorder=sc->temporal_reordering; *slice=sc->slice_offset; *size=sc->frame_size;
    return true;
}
bool ff_vive_mxf_mux_entry(uint64_t ctx,uint64_t i,uint64_t *flags,uint64_t *temporal,uint64_t *pos,uint64_t *slice)
{
    const MXFIndexEntry *e=mux_state(ctx)->index_entries+(int64_t)i;
    *flags=e->flags; *temporal=e->temporal_ref; *pos=e->offset; *slice=e->slice_offset;
    return true;
}
bool ff_vive_mxf_mux_random_access(uint64_t ctx,uint64_t i,uint64_t flags)
{ mux_state(ctx)->index_entries[i].flags=flags; return true; }
bool ff_vive_mxf_mux_remember(uint64_t ctx,uint64_t key,uint64_t gop,uint64_t b_count)
{
    MXFStreamContext *sc=mux_stream(ctx,0);
    mux_state(ctx)->last_key_index=key; sc->max_gop=gop; sc->b_picture_count=b_count;
    return true;
}
bool ff_vive_mxf_mux_segment_end(uint64_t ctx,uint64_t key,uint64_t next_unit)
{
    MXFContext *m=mux_state(ctx);
    m->last_key_index=key; m->last_indexed_edit_unit=next_unit; m->edit_units_count=0;
    return true;
}
bool ff_vive_mxf_mux_bad_offset(uint64_t ctx,uint64_t offset)
{
    av_log(mux_format(ctx),AV_LOG_ERROR,"Current implementation requires frame offset (%d) "
           "to be within the range of [%d,%d]. Please reduce encoder GOP size, "
           "or add support for wider frame offset ranges.\n",(int)offset,INT8_MIN,INT8_MAX);
    return true;
}
bool ff_vive_mxf_mux_missing_frames(uint64_t ctx)
{ av_log(mux_format(ctx),AV_LOG_WARNING,"missing frames\n"); return true; }

static int mux_index(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    MXFStreamContext *sc=s->streams[0]->priv_data;
    uint64_t status;
    av_log(s,AV_LOG_DEBUG,"edit units count %d\n",m->edit_units_count);
    av_assert0(vive_mxf_mux_index((uintptr_t)s,(uintptr_t)s->pb,s->nb_streams,m->edit_unit_byte_count,
        m->edit_units_count,m->last_indexed_edit_unit,m->last_key_index,sc->max_gop,sc->b_picture_count,
        m->time_base.num,m->time_base.den,IndexTableSegment,AVERROR_PATCHWELCOME,&status));
    return (int)status;
}
