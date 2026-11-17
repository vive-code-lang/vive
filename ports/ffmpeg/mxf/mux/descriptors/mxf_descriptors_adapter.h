/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MXF_DESCRIPTORS_LOCAL
#include VIVE_MXF_DESCRIPTORS_LOCAL
#else
#include "mxf_descriptors.h"
#endif

typedef struct MXFDescriptorCall {
    AVFormatContext *format;
    AVStream *stream;
} MXFDescriptorCall;

static MXFDescriptorCall *desc_call(uint64_t job) { return (MXFDescriptorCall *)(uintptr_t)job; }
static MXFContext *desc_mux(uint64_t job) { return desc_call(job)->format->priv_data; }
static MXFStreamContext *desc_stream(uint64_t job) { return desc_call(job)->stream->priv_data; }
static AVCodecParameters *desc_codec(uint64_t job) { return desc_call(job)->stream->codecpar; }
static AVIOContext *desc_io(uint64_t job) { return desc_call(job)->format->pb; }

bool ff_vive_mxf_desc_tag(uint64_t job, uint64_t size, uint64_t tag)
{ mxf_write_local_tag(desc_call(job)->format, size, tag); return true; }
bool ff_vive_mxf_desc_scalar(uint64_t job, uint64_t size, uint64_t value)
{
    AVIOContext *io = desc_io(job);
    switch (size) {
    case 1: avio_w8(io, value); break;
    case 2: avio_wb16(io, value); break;
    case 4: avio_wb32(io, value); break;
    case 8: avio_wb64(io, value); break;
    }
    return true;
}
bool ff_vive_mxf_desc_raw(uint64_t job, uint64_t data, uint64_t n)
{ avio_write(desc_io(job), (const uint8_t *)(uintptr_t)data, n); return true; }
bool ff_vive_mxf_desc_uid(uint64_t job, uint64_t type, uint64_t ordinal)
{ mxf_write_uuid(desc_io(job), type, ordinal); return true; }
bool ff_vive_mxf_desc_key(uint64_t job, uint64_t kind, uint64_t *out)
{
    const MXFStreamContext *sc = desc_stream(job);
    static const uint8_t *const keys[] = { NULL, mxf_wav_descriptor_key, mxf_aes3_descriptor_key,
        mxf_generic_sound_descriptor_key, mxf_s436m_anc_descriptor_key, mxf_avc_subdescriptor_key,
        mxf_jpeg2000_subdescriptor_key, mxf_ffv1_subdescriptor_key };
    switch (kind) {
    case 0: *out=(uintptr_t)sc->picture_descriptor_key; break;
    case 8: *out=(uintptr_t)sc->container_ul; break;
    case 9: *out=(uintptr_t)sc->codec_ul; break;
    default: *out=(uintptr_t)keys[kind]; break;
    }
    return true;
}
bool ff_vive_mxf_desc_ber(uint64_t job, uint64_t length)
{ klv_encode_ber4_length(desc_io(job), length); return true; }
bool ff_vive_mxf_desc_tell(uint64_t job, uint64_t *pos) { *pos=avio_tell(desc_io(job)); return true; }
bool ff_vive_mxf_desc_finish(uint64_t job, uint64_t pos) { mxf_update_klv_size(desc_io(job), pos); return true; }

bool ff_vive_mxf_desc_format(uint64_t job, uint64_t *index, uint64_t *d10, uint64_t *atom, uint64_t *pcm,
                             uint64_t *rate, uint64_t *tn, uint64_t *td)
{
    MXFDescriptorCall *call=desc_call(job);
    const AVCodecParameters *p=desc_codec(job);
    const MXFContext *m=desc_mux(job);
    *index=call->stream->index; *d10=IS_D10(call->format); *atom=IS_OPATOM(call->format);
    *pcm=p->codec_id==AV_CODEC_ID_PCM_S16LE || p->codec_id==AV_CODEC_ID_PCM_S24LE;
    *rate=p->sample_rate; *tn=m->time_base.num; *td=m->time_base.den; return true;
}
bool ff_vive_mxf_desc_geometry(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *interlaced,
                               uint64_t *dominance, uint64_t *codec, uint64_t *cid, uint64_t *kind)
{
    const AVCodecParameters *p=desc_codec(job);
    const MXFStreamContext *sc=desc_stream(job);
    switch (p->codec_id) {
    case AV_CODEC_ID_DVVIDEO: *codec=1; break;
    case AV_CODEC_ID_DNXHD: *codec=2; break;
    case AV_CODEC_ID_MPEG2VIDEO: *codec=3; break;
    case AV_CODEC_ID_H264: *codec=4; break;
    default: *codec=0; break;
    }
    *w=p->width; *h=p->height; *interlaced=sc->interlaced; *dominance=sc->field_dominance; *cid=sc->cid;
    *kind=sc->picture_descriptor_key==&mxf_rgba_descriptor_key ? 1 :
          sc->picture_descriptor_key==&mxf_mpegvideo_descriptor_key ? 2 : 0;
    return true;
}
bool ff_vive_mxf_desc_pixel(uint64_t job, uint64_t *depth, uint64_t *logw, uint64_t *logh, uint64_t *range, uint64_t *components)
{
    const AVCodecParameters *p=desc_codec(job);
    const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(p->format);
    *depth=d->comp[0].depth; *logw=d->log2_chroma_w; *logh=d->log2_chroma_h;
    *range=p->color_range; *components=d->nb_components; return true;
}
bool ff_vive_mxf_desc_chroma(uint64_t job, uint64_t *value)
{ MXFDescriptorCall *c=desc_call(job); *value=choose_chroma_location(c->format,c->stream); return true; }
bool ff_vive_mxf_desc_color(uint64_t job, uint64_t which, uint64_t *addr)
{
    const AVCodecParameters *p=desc_codec(job);
    const MXFCodecUL *tables[]={ff_mxf_color_primaries_uls,ff_mxf_color_trc_uls,ff_mxf_color_space_uls};
    const int ids[]={p->color_primaries,p->color_trc,p->color_space};
    const MXFCodecUL *entry=mxf_get_codec_ul_by_id(tables[which],ids[which]);
    *addr=entry->uid[0] ? (uintptr_t)entry->uid : 0; return true;
}
bool ff_vive_mxf_desc_picture_fields(uint64_t job, uint64_t *standard, uint64_t *n, uint64_t *d, uint64_t *sub)
{
    const MXFStreamContext *sc=desc_stream(job);
    *standard=sc->signal_standard; *n=sc->aspect_ratio.num; *d=sc->aspect_ratio.den; *sub=sc->sub_descriptor; return true;
}
bool ff_vive_mxf_desc_mastering(uint64_t job, uint64_t *data, uint64_t *p, uint64_t *l)
{
    const AVCodecParameters *par=desc_codec(job);
    const AVPacketSideData *sd=av_packet_side_data_get(par->coded_side_data,par->nb_coded_side_data,AV_PKT_DATA_MASTERING_DISPLAY_METADATA);
    const AVMasteringDisplayMetadata *m=sd ? (const AVMasteringDisplayMetadata *)sd->data : NULL;
    *data=(uintptr_t)m; *p=m && m->has_primaries; *l=m && m->has_luminance; return true;
}
bool ff_vive_mxf_desc_coordinate(uint64_t data, uint64_t i, uint64_t *n, uint64_t *d)
{
    const AVMasteringDisplayMetadata *m=(const AVMasteringDisplayMetadata *)(uintptr_t)data;
    AVRational q=i<6 ? m->display_primaries[i/2][i%2] : i<8 ? m->white_point[i-6] : i==8 ? m->max_luminance : m->min_luminance;
    *n=q.num; *d=q.den; return true;
}
bool ff_vive_mxf_desc_warn(uint64_t job, uint64_t which)
{
    static const char *const messages[]={
        "Not writing mastering display primaries. Missing data.",
        "Not writing mastering display luminances. Missing data.",
        "the number of audio channels shall be 4 or 8 : the output will not comply to MXF D-10 specs, use -d10_channelcount to fix this",
        "d10_channelcount < actual number of audio channels : some channels will be discarded",
        "d10_channelcount shall be set to 4 or 8 : the output will not comply to MXF D-10 specs"
    };
    av_log(which<2 ? NULL : desc_call(job)->format,which<2 ? AV_LOG_VERBOSE : AV_LOG_WARNING,"%s\n",messages[which]);
    return true;
}
bool ff_vive_mxf_desc_mpeg(uint64_t job, uint64_t *bits, uint64_t *profile, uint64_t *level, uint64_t *delay,
                           uint64_t *closed, uint64_t *gop, uint64_t *b)
{
    const AVCodecParameters *p=desc_codec(job);
    const MXFStreamContext *sc=desc_stream(job);
    *bits=sc->video_bit_rate; *profile=p->profile; *level=p->level; *delay=sc->low_delay;
    *closed=sc->seq_closed_gop; *gop=sc->max_gop; *b=sc->b_picture_count; return true;
}
bool ff_vive_mxf_desc_jpeg(uint64_t job, uint64_t *cap, uint64_t *x0, uint64_t *y0, uint64_t *xt,
                           uint64_t *yt, uint64_t *xt0, uint64_t *yt0, uint64_t *components)
{
    const j2k_info_t *j=&desc_stream(job)->j2k_info;
    *cap=j->j2k_rsiz; *x0=j->j2k_x0siz; *y0=j->j2k_y0siz; *xt=j->j2k_xtsiz; *yt=j->j2k_ytsiz;
    *xt0=j->j2k_xt0siz; *yt0=j->j2k_yt0siz; *components=(uintptr_t)j->j2k_comp_desc; return true;
}
bool ff_vive_mxf_desc_ffv(uint64_t job, uint64_t *data, uint64_t *size, uint64_t *version, uint64_t *micro)
{
    const MXFStreamContext *sc=desc_stream(job); const AVCodecParameters *p=desc_codec(job);
    *data=(uintptr_t)p->extradata; *size=p->extradata_size; *version=(*sc->codec_ul)[14]; *micro=sc->micro_version; return true;
}
bool ff_vive_mxf_desc_sound_fields(uint64_t job, uint64_t *channels, uint64_t *setting, uint64_t *bits, uint64_t *align,
                                   uint64_t *footer, uint64_t *body, uint64_t *unit)
{
    const AVCodecParameters *p=desc_codec(job); const MXFContext *m=desc_mux(job);
    *channels=p->ch_layout.nb_channels; *setting=m->channel_count; *bits=av_get_bits_per_sample(p->codec_id);
    *align=p->block_align; *footer=m->footer_partition_offset; *body=m->body_offset; *unit=m->edit_unit_byte_count; return true;
}

static int mxf_write_cdci_desc(AVFormatContext *s, AVStream *st)
{
    MXFDescriptorCall call={s,st};
    av_assert0(vive_mxf_desc_picture((uintptr_t)&call));
    return 0;
}
static int desc_write_sound(AVFormatContext *s, AVStream *st, unsigned key)
{
    MXFDescriptorCall call={s,st};
    av_assert0(vive_mxf_desc_sound((uintptr_t)&call,key));
    return 0;
}
static int mxf_write_wav_desc(AVFormatContext *s, AVStream *st) { return desc_write_sound(s,st,1); }
static int mxf_write_aes3_desc(AVFormatContext *s, AVStream *st) { return desc_write_sound(s,st,2); }
static int mxf_write_generic_sound_desc(AVFormatContext *s, AVStream *st) { return desc_write_sound(s,st,3); }
static int mxf_write_s436m_anc_desc(AVFormatContext *s, AVStream *st)
{
    MXFDescriptorCall call={s,st};
    av_assert0(vive_mxf_desc_anc((uintptr_t)&call));
    return 0;
}
