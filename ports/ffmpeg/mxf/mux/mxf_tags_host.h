/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_mxf_mux_features(uint64_t ctx,uint64_t i,uint64_t *avc,uint64_t *sub,uint64_t *rgba,uint64_t *mastering,uint64_t *ffv1,uint64_t *jpeg)
{
    AVCodecParameters *p=mux_format(ctx)->streams[i]->codecpar; MXFStreamContext *sc=mux_stream(ctx,i);
    *avc=p->codec_id==AV_CODEC_ID_H264; *sub=!!sc->sub_descriptor; *rgba=sc->picture_descriptor_key==&mxf_rgba_descriptor_key;
    *mastering=!!av_packet_side_data_get(p->coded_side_data,p->nb_coded_side_data,AV_PKT_DATA_MASTERING_DISPLAY_METADATA);
    *ffv1=p->codec_id==AV_CODEC_ID_FFV1; *jpeg=p->codec_id==AV_CODEC_ID_JPEG2000; return true;
}
bool ff_vive_mxf_mux_tag_number(uint64_t i,uint64_t *tag) { *tag=mxf_local_tag_batch[i].local_tag; return true; }
bool ff_vive_mxf_mux_tag_ul(uint64_t io,uint64_t i) { avio_write(mux_io(io),mxf_local_tag_batch[i].uid,16); return true; }
bool ff_vive_mxf_mux_mapping(uint64_t i,uint64_t *id,uint64_t *kind)
{ *id=mxf_essence_mappings[i].id; *kind=mxf_essence_mappings[i].index; return true; }
bool ff_vive_mxf_mux_codec_entry(uint64_t table,uint64_t i,uint64_t *end,uint64_t *id)
{ const MXFCodecUL *ul=(const MXFCodecUL *)(uintptr_t)table+i; *end=!ul->uid[0]; *id=ul->id; return true; }
bool ff_vive_mxf_mux_element_number(uint64_t ctx,uint64_t i,uint64_t *v) { *v=mux_stream(ctx,i)->track_essence_element_key[15]; return true; }
static void mux_primer(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    av_assert0(vive_mxf_mux_primer((uintptr_t)s,(uintptr_t)s->pb,m->unused_tags,sizeof(m->unused_tags),s->nb_streams,m->store_user_comments));
}
static void mux_local_tag(AVFormatContext *s,int size,int tag)
{
    MXFContext *m=s->priv_data; uint64_t valid;
    av_assert0(vive_mxf_mux_local_tag((uintptr_t)s->pb,m->unused_tags,sizeof(m->unused_tags),tag,size,&valid) && valid);
}
static int mux_essence_index(enum AVCodecID id) { uint64_t index; av_assert0(vive_mxf_mux_essence_index(id,&index)); return index; }
static const MXFCodecUL *mux_codec_ul(const MXFCodecUL *uls,int id)
{ uint64_t i; av_assert0(vive_mxf_mux_codec_ul((uintptr_t)uls,id,&i)); return uls+i; }
static void mux_refs(AVIOContext *pb,int count) { av_assert0(vive_mxf_mux_refs((uintptr_t)pb,count)); }
static void mux_containers(AVFormatContext *s)
{
    MXFContext *m=s->priv_data;
    av_assert0(vive_mxf_mux_containers((uintptr_t)s,(uintptr_t)s->pb,s->nb_streams,m->essence_container_count));
}
