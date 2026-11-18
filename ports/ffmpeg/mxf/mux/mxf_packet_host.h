/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct VVMXFPacket {
    AVFormatContext *s;
    AVStream *st;
    AVPacket *pkt;
    MXFIndexEntry index;
} VVMXFPacket;
static VVMXFPacket *mux_packet_job(uint64_t job) { return (VVMXFPacket *)(uintptr_t)job; }
static const enum AVCodecID mux_inspected_codecs[] = { AV_CODEC_ID_NONE, AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_DNXHD,
    AV_CODEC_ID_PRORES, AV_CODEC_ID_DVVIDEO, AV_CODEC_ID_H264, AV_CODEC_ID_FFV1, AV_CODEC_ID_JPEG2000 };
bool ff_vive_mxf_mux_packet_state(uint64_t ctx,uint64_t *written,uint64_t *fixed,uint64_t *units,uint64_t *body,uint64_t *cbr)
{
    MXFContext *m=mux_state(ctx);
    *written=m->header_written; *fixed=m->edit_unit_byte_count; *units=m->edit_units_count; *body=m->body_offset; *cbr=m->cbr_index;
    return true;
}
bool ff_vive_mxf_mux_reserve(uint64_t ctx,uint64_t n,uint64_t *status)
{
    MXFContext *m=mux_state(ctx);
    *status=av_reallocp_array(&m->index_entries,n,sizeof(*m->index_entries));
    return true;
}
bool ff_vive_mxf_mux_inspect(uint64_t job,uint64_t kind,uint64_t *valid,uint64_t *flags)
{
    VVMXFPacket *p=mux_packet_job(job);
    int rc=0;
    switch (mux_inspected_codecs[kind]) {
    case AV_CODEC_ID_MPEG2VIDEO: rc=mxf_parse_mpeg2_frame(p->s,p->st,p->pkt,&p->index); break;
    case AV_CODEC_ID_DNXHD: rc=mxf_parse_dnxhd_frame(p->s,p->st,p->pkt); break;
    case AV_CODEC_ID_PRORES: rc=mxf_parse_prores_frame(p->s,p->st,p->pkt); break;
    case AV_CODEC_ID_DVVIDEO: rc=mxf_parse_dv_frame(p->s,p->st,p->pkt); break;
    case AV_CODEC_ID_H264: rc=mxf_parse_h264_frame(p->s,p->st,p->pkt,&p->index); break;
    case AV_CODEC_ID_FFV1: rc=mxf_parse_ffv1_frame(p->s,p->st,p->pkt); break;
    case AV_CODEC_ID_JPEG2000: rc=mxf_parse_jpeg2000_frame(p->s,p->st,p->pkt); break;
    default: break;
    }
    *valid=!!rc; *flags=p->index.flags;
    return true;
}
bool ff_vive_mxf_mux_packet_frame_size(uint64_t job,uint64_t *size)
{ *size=((MXFStreamContext *)mux_packet_job(job)->st->priv_data)->frame_size; return true; }
bool ff_vive_mxf_mux_layout(uint64_t ctx) { mxf_compute_edit_unit_byte_count(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_opened(uint64_t ctx) { mux_state(ctx)->header_written=1; return true; }
bool ff_vive_mxf_mux_save_entry(uint64_t job,uint64_t i,uint64_t pos)
{
    VVMXFPacket *p=mux_packet_job(job);
    MXFIndexEntry *e=((MXFContext *)p->s->priv_data)->index_entries+i;
    e->offset=pos; e->flags=p->index.flags; e->temporal_ref=p->index.temporal_ref;
    return true;
}
bool ff_vive_mxf_mux_set_units(uint64_t ctx,uint64_t n) { mux_state(ctx)->edit_units_count=n; return true; }
bool ff_vive_mxf_mux_set_body(uint64_t ctx,uint64_t n) { mux_state(ctx)->body_offset=n; return true; }
bool ff_vive_mxf_mux_system_item(uint64_t ctx) { mxf_write_system_item(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_slice_base(uint64_t ctx,uint64_t i,uint64_t *v) { *v=mux_state(ctx)->index_entries[i].offset; return true; }
bool ff_vive_mxf_mux_set_slice(uint64_t ctx,uint64_t i,uint64_t v) { mux_state(ctx)->index_entries[i].slice_offset=v; return true; }
bool ff_vive_mxf_mux_d10_packet(uint64_t job)
{ VVMXFPacket *p=mux_packet_job(job); mxf_write_d10_audio_packet(p->s,p->st,p->pkt); return true; }
bool ff_vive_mxf_mux_report(uint64_t job,uint64_t event,uint64_t kind)
{
    VVMXFPacket *p=mux_packet_job(job);
    static const char *const fields[] = { "", "mpeg2 profile and level", "dnxhd profile", "prores profile",
        "dv profile", "h264 profile", "ffv1 version", "jpeg2000 profile" };
    switch (event) {
    case 0: av_log(p->s,AV_LOG_ERROR,"Received non-video packet before header has been written\n"); break;
    case 1: av_log(p->s,AV_LOG_ERROR,"could not allocate index entries\n"); break;
    case 2: av_log(p->s,AV_LOG_ERROR,"could not get %s\n",fields[kind]); break;
    case 3: av_log(p->s,AV_LOG_ERROR,"track %d: frame size does not match index unit size, %d != %d\n",
           p->st->index,p->pkt->size,((MXFStreamContext *)p->st->priv_data)->frame_size); break;
    case 4: av_log(p->s,AV_LOG_ERROR,"No packets in first stream\n"); break;
    }
    return true;
}

static int mux_packet(AVFormatContext *s,AVPacket *pkt)
{
    AVStream *st=s->streams[pkt->stream_index];
    VVMXFPacket job={.s=s,.st=st,.pkt=pkt};
    unsigned kind=0;
    for (unsigned i=1; i<FF_ARRAY_ELEMS(mux_inspected_codecs); ++i)
        if (st->codecpar->codec_id == mux_inspected_codecs[i]) { kind=i; break; }
    uint64_t status;
    av_assert0(vive_mxf_mux_packet((uintptr_t)s,(uintptr_t)s->pb,(uintptr_t)&job,pkt->data,pkt->size,
        pkt->stream_index,st->index,kind,st->codecpar->codec_type==AVMEDIA_TYPE_VIDEO,
        st->codecpar->codec_type==AVMEDIA_TYPE_AUDIO,IS_OPATOM(s),IS_D10(s),AVERROR_INVALIDDATA,AVERROR_PATCHWELCOME,&status));
    return (int)status;
}
static int mux_bitstream(AVFormatContext *s,AVStream *st,const AVPacket *pkt)
{
    uint64_t need;
    av_assert0(vive_mxf_mux_annexb(pkt->data,pkt->size,st->codecpar->codec_id==AV_CODEC_ID_H264,&need));
    return need ? ff_stream_add_bitstream_filter(st,"h264_mp4toannexb",NULL) : 1;
}
