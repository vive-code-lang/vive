/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVIOContext *mux_io(uint64_t io) { return (AVIOContext *)(uintptr_t)io; }
static AVFormatContext *mux_format(uint64_t ctx) { return (AVFormatContext *)(uintptr_t)ctx; }
static MXFContext *mux_state(uint64_t ctx) { return mux_format(ctx)->priv_data; }
static MXFStreamContext *mux_stream(uint64_t ctx, unsigned i) { return mux_format(ctx)->streams[i]->priv_data; }

bool ff_vive_mxf_mux_be(uint64_t io, uint64_t width, uint64_t value)
{
    AVIOContext *p = mux_io(io);
    switch (width) {
    case 1: avio_w8(p,value); break;
    case 2: avio_wb16(p,value); break;
    case 3: avio_wb24(p,value); break;
    case 4: avio_wb32(p,value); break;
    case 8: avio_wb64(p,value); break;
    }
    return true;
}

bool ff_vive_mxf_mux_le(uint64_t io, uint64_t width, uint64_t value)
{
    AVIOContext *p = mux_io(io);
    switch (width) {
    case 1: avio_w8(p,value); break;
    case 2: avio_wl16(p,value); break;
    case 4: avio_wl32(p,value); break;
    case 8: avio_wl64(p,value); break;
    }
    return true;
}

bool ff_vive_mxf_mux_bytes(uint64_t io, const uint8_t *data, size_t size, uint64_t length)
{ avio_write(mux_io(io), data, length); return true; }
bool ff_vive_mxf_mux_zeros(uint64_t io, uint64_t count) { ffio_fill(mux_io(io), 0, count); return true; }
bool ff_vive_mxf_mux_tell(uint64_t io, uint64_t *pos) { *pos=avio_tell(mux_io(io)); return true; }
bool ff_vive_mxf_mux_seek(uint64_t io, uint64_t pos) { avio_seek(mux_io(io), pos, SEEK_SET); return true; }
bool ff_vive_mxf_mux_ber(uint64_t io, uint64_t octets, uint64_t length)
{
    AVIOContext *p = mux_io(io);
    if (octets == 3) klv_encode_ber4_length(p,length);
    else if (octets == 8) klv_encode_ber9_length(p,length);
    else klv_encode_ber_length(p,length);
    return true;
}

bool ff_vive_mxf_mux_ul(uint64_t io, uint64_t key)
{
    static const uint8_t *const labels[] = { klv_fill_key, system_metadata_pack_key, multiple_desc_ul,
        system_metadata_package_set_key, ff_mxf_random_index_pack_key, index_table_segment_key,
        body_partition_key, footer_partition_key, header_open_partition_key, header_closed_partition_key,
        op1a_ul, opatom_ul, primer_pack_key, header_metadata_key, product_uid, mxf_indirect_value_utf16le, uuid_base, umid_ul };
    avio_write(mux_io(io), labels[key], key == 13 || key == 17 ? 13 : key == 15 ? 17 : key == 16 ? 10 : 16);
    return true;
}
bool ff_vive_mxf_mux_stream_ul(uint64_t ctx, uint64_t io, uint64_t stream, uint64_t element)
{
    const MXFStreamContext *sc = mux_stream(ctx,stream);
    avio_write(mux_io(io), element ? sc->track_essence_element_key : *sc->container_ul, 16);
    return true;
}
bool ff_vive_mxf_mux_body_at(uint64_t ctx, uint64_t i, uint64_t *pos)
{ *pos=mux_state(ctx)->body_partition_offset[i]; return true; }
bool ff_vive_mxf_mux_tag(uint64_t ctx, uint64_t length, uint64_t tag)
{ mxf_write_local_tag(mux_format(ctx),length,tag); return true; }
bool ff_vive_mxf_mux_uuid(uint64_t io, uint64_t kind, uint64_t ordinal)
{ mxf_write_uuid(mux_io(io),kind,ordinal); return true; }
bool ff_vive_mxf_mux_umid(uint64_t ctx, uint64_t kind)
{ mxf_write_umid(mux_format(ctx),kind); return true; }

static void mux_rewrite(AVIOContext *pb, int64_t start) { av_assert0(vive_mxf_mux_rewrite_length((uintptr_t)pb,start)); }

static int mux_write_ber(AVIOContext *pb, uint64_t length, unsigned octets)
{
    uint8_t encoded[9];
    uint64_t short_form;
    av_assert0(vive_mxf_mux_write_ber((uintptr_t)pb,encoded,sizeof(encoded),length,octets,&short_form));
    return short_form;
}
static int mux_write_short_ber(AVIOContext *pb,uint64_t length) { return mux_write_ber(pb,length,0); }
static void mux_write_ber4(AVIOContext *pb,int length) { mux_write_ber(pb,length,3); }
static void mux_write_ber9(AVIOContext *pb,uint64_t length) { mux_write_ber(pb,length,8); }

static void mux_set_id(AVIOContext *pb,enum MXFMetadataSetType type,int value)
{ av_assert0(vive_mxf_mux_set_id((uintptr_t)pb,type,value)); }
static void mux_material_id(AVFormatContext *s,int type)
{
    MXFContext *m=s->priv_data;
    av_assert0(vive_mxf_mux_material_id((uintptr_t)s->pb,m->umid,sizeof(m->umid),m->instance_number,type));
}
