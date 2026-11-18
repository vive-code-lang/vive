/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_mxf_mux_metadata_state(uint64_t ctx,uint64_t *streams,uint64_t *containers,uint64_t *atom,uint64_t *comments,uint64_t *stamp,uint64_t *exact)
{
    AVFormatContext *s=mux_format(ctx); MXFContext *m=mux_state(ctx);
    *streams=s->nb_streams; *containers=m->essence_container_count; *atom=IS_OPATOM(s); *comments=m->store_user_comments;
    *stamp=m->timestamp; *exact=!!(s->flags&AVFMT_FLAG_BITEXACT); return true;
}
bool ff_vive_mxf_mux_meta_rates(uint64_t ctx,uint64_t *n,uint64_t *d,uint64_t *tn,uint64_t *td)
{
    MXFContext *m=mux_state(ctx); *n=m->time_base.num; *d=m->time_base.den;
    *tn=m->tc.rate.num; *td=m->tc.rate.den; return true;
}
bool ff_vive_mxf_mux_meta_times(uint64_t ctx,uint64_t *start,uint64_t *base,uint64_t *drop,uint64_t *duration,uint64_t *body,uint64_t *size)
{
    MXFContext *m=mux_state(ctx); *start=m->tc.start; *base=m->timecode_base;
    *drop=!!(m->tc.flags&AV_TIMECODE_FLAG_DROPFRAME); *duration=m->duration; *body=m->body_offset; *size=m->edit_unit_byte_count; return true;
}
bool ff_vive_mxf_mux_meta_track(uint64_t ctx,uint64_t n,uint64_t *id,uint64_t *num,uint64_t *audio)
{
    AVStream *st=n?mux_format(ctx)->streams[n-1]:mux_state(ctx)->timecode_track;
    MXFStreamContext *sc=st->priv_data;
    *id=st->index+2; *num=AV_RB32(sc->track_essence_element_key+12);
    *audio=n && st->codecpar->codec_type==AVMEDIA_TYPE_AUDIO; return true;
}
bool ff_vive_mxf_mux_data_label(uint64_t ctx,uint64_t io,uint64_t n)
{
    const uint8_t *key=smpte_12m_timecode_track_data_ul;
    if (n) {
        AVCodecParameters *p=mux_format(ctx)->streams[n-1]->codecpar;
        key=mxf_get_codec_ul_by_id(ff_mxf_data_definition_uls,p->codec_id==AV_CODEC_ID_EIA_608?AVMEDIA_TYPE_DATA:p->codec_type)->uid;
    }
    avio_write(mux_io(io),key,16); return true;
}
bool ff_vive_mxf_mux_descriptor(uint64_t ctx,uint64_t n,uint64_t *rc)
{
    AVFormatContext *s=mux_format(ctx); AVStream *st=s->streams[n];
    *rc=mxf_essence_container_uls[mux_stream(ctx,n)->index].write_desc(s,st); return true;
}
bool ff_vive_mxf_mux_meta_text(uint64_t ctx,uint64_t n,uint64_t key,uint64_t *text)
{
    static const char *const fields[]={"material_package_name","file_package_name","reel_name","company_name","product_name","product_version"};
    AVFormatContext *s=mux_format(ctx);
    const AVDictionaryEntry *e=av_dict_get(n?s->streams[n-1]->metadata:s->metadata,fields[key],NULL,0);
    *text=(uintptr_t)(e?e->value:NULL); return true;
}
bool ff_vive_mxf_mux_literal(uint64_t i,uint64_t *value)
{
    static const char *const text[]={"FFmpeg","OP1a Muxer","OPAtom Muxer",PLATFORM_IDENT,"Lavf",AV_STRINGIFY(LIBAVFORMAT_VERSION),"0.0.0"};
    *value=(uintptr_t)text[i]; return true;
}
bool ff_vive_mxf_mux_text_units(uint64_t value,uint64_t *n)
{
    const uint8_t *src=(const uint8_t *)(uintptr_t)value;
    return vive_mxf_mux_utf16(src,strlen((const char *)src)+1,n);
}
bool ff_vive_mxf_mux_text_write(uint64_t io,uint64_t value,uint64_t little)
{
    const char *text=(const char *)(uintptr_t)value;
    if (little) avio_put_str16le(mux_io(io),text); else avio_put_str16be(mux_io(io),text); return true;
}
bool ff_vive_mxf_mux_bad_utf8(uint64_t unused) { av_log(NULL,AV_LOG_ERROR,"Invalid UTF8 sequence in mxf_utf16len\n\n"); return true; }
bool ff_vive_mxf_mux_long_text(uint64_t size)
{ av_log(NULL,AV_LOG_ERROR,"utf16 local tag size %"PRIx64" invalid (too large), ignoring\n",size); return true; }
bool ff_vive_mxf_mux_version(uint64_t ctx,uint64_t *major,uint64_t *minor,uint64_t *micro)
{ *major=LIBAVFORMAT_VERSION_MAJOR; *minor=LIBAVFORMAT_VERSION_MINOR; *micro=LIBAVFORMAT_VERSION_MICRO; return true; }
bool ff_vive_mxf_mux_tagged(uint64_t ctx,uint64_t *n) { *n=mux_state(ctx)->tagged_value_count; return true; }
bool ff_vive_mxf_mux_next_comment(uint64_t ctx,uint64_t last,uint64_t *entry,uint64_t *name,uint64_t *value)
{
    const AVDictionaryEntry *e=av_dict_get(mux_format(ctx)->metadata,"comment_",(const AVDictionaryEntry *)(uintptr_t)last,AV_DICT_IGNORE_SUFFIX);
    *entry=(uintptr_t)e; *name=(uintptr_t)(e?e->key+8:NULL); *value=(uintptr_t)(e?e->value:NULL); return true;
}
bool ff_vive_mxf_mux_max_comments(uint64_t ctx)
{ av_log(mux_format(ctx),AV_LOG_ERROR,"too many tagged values, ignoring remaining\n"); return true; }
bool ff_vive_mxf_mux_set_tagged(uint64_t ctx,uint64_t value) { mux_state(ctx)->tagged_value_count=value; return true; }
bool ff_vive_mxf_mux_set_track_instance(uint64_t ctx,uint64_t i) { mux_state(ctx)->track_instance_count=i; return true; }
static int mux_header_metadata(AVFormatContext *s)
{ uint64_t rc; av_assert0(vive_mxf_mux_metadata((uintptr_t)s,(uintptr_t)s->pb,&rc)); return rc; }
