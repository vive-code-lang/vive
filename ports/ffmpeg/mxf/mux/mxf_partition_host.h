/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_mxf_mux_append_partition(uint64_t ctx,uint64_t pos,uint64_t *status)
{
    MXFContext *m=mux_state(ctx);
    int rc=av_reallocp_array(&m->body_partition_offset,m->body_partitions_count+1,sizeof(*m->body_partition_offset));
    if (rc < 0) m->body_partitions_count=0;
    else m->body_partition_offset[m->body_partitions_count++]=pos;
    *status=rc;
    return true;
}
bool ff_vive_mxf_mux_containers(uint64_t ctx) { mxf_write_essence_container_refs(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_primer(uint64_t ctx) { mxf_write_primer_pack(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_header_sets(uint64_t ctx) { mxf_write_header_metadata_sets(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_marker(uint64_t io)
{ avio_write_marker(mux_io(io),AV_NOPTS_VALUE,AVIO_DATA_MARKER_FLUSH_POINT); return true; }
bool ff_vive_mxf_mux_partition_call(uint64_t ctx,uint64_t body,uint64_t index,uint64_t key,uint64_t metadata,uint64_t *result)
{
    static const uint8_t *const labels[] = { NULL,body_partition_key,footer_partition_key,header_open_partition_key,header_closed_partition_key };
    *result=mxf_write_partition(mux_format(ctx),body,index,labels[key],metadata);
    return true;
}
bool ff_vive_mxf_mux_index_call(uint64_t ctx,uint64_t *result) { *result=mxf_write_index_table_segment(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_duration(uint64_t ctx,uint64_t value) { mux_state(ctx)->duration=value; return true; }
bool ff_vive_mxf_mux_footer_position(uint64_t ctx,uint64_t value) { mux_state(ctx)->footer_partition_offset=value; return true; }
bool ff_vive_mxf_mux_write_random(uint64_t ctx) { mxf_write_random_index_pack(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_write_atom_body(uint64_t ctx,uint64_t *status) { *status=mxf_write_opatom_body_partition(mux_format(ctx)); return true; }

static int mux_partition(AVFormatContext *s,int bodysid,int indexsid,const uint8_t *key,int metadata)
{
    MXFContext *m=s->priv_data;
    uint64_t status;
    av_assert0(vive_mxf_mux_partition((uintptr_t)s,(uintptr_t)s->pb,key,key?16:0,bodysid,indexsid,metadata,
        m->edit_unit_byte_count,m->edit_units_count,s->nb_streams,m->essence_container_count,m->body_partitions_count,
        m->footer_partition_offset,m->body_offset,IS_OPATOM(s),&status));
    return (int)status;
}
static int mux_atom_body(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    uint64_t status;
    av_assert0(vive_mxf_mux_atom_body((uintptr_t)s,(uintptr_t)s->pb,m->header_written,m->body_offset,&status));
    return (int)status;
}
static int mux_footer(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    uint64_t status;
    av_assert0(vive_mxf_mux_footer((uintptr_t)s,(uintptr_t)s->pb,m->header_written,IS_OPATOM(s),!!m->body_partition_offset,
        m->edit_unit_byte_count,m->last_indexed_edit_unit,m->edit_units_count,m->body_partitions_count,
        !!(s->pb->seekable & AVIO_SEEKABLE_NORMAL),AVERROR_UNKNOWN,&status));
    return (int)status;
}
