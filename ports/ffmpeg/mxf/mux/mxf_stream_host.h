/* SPDX-License-Identifier: LGPL-2.1-or-later */
static AVStream *mux_track(uint64_t p) { return (AVStream *)(uintptr_t)p; }
static MXFStreamContext *mux_track_state(uint64_t p) { return mux_track(p)->priv_data; }
bool ff_vive_mxf_mux_open_track(uint64_t ctx,uint64_t i,uint64_t *track)
{
    AVStream *st=mux_format(ctx)->streams[i];
    MXFStreamContext *sc=av_mallocz(sizeof(*sc));
    *track=(uintptr_t)(sc ? st : NULL);
    if (sc) { st->priv_data=sc; sc->index=-1; }
    return true;
}
bool ff_vive_mxf_mux_track_identity(uint64_t track,uint64_t *media,uint64_t *codec,uint64_t *index)
{
    enum AVCodecID id=mux_track(track)->codecpar->codec_id;
    enum AVMediaType type=mux_track(track)->codecpar->codec_type;
    static const enum AVCodecID ids[]={AV_CODEC_ID_NONE,AV_CODEC_ID_MPEG2VIDEO,AV_CODEC_ID_DNXHD,
        AV_CODEC_ID_DVVIDEO,AV_CODEC_ID_PCM_S16LE,AV_CODEC_ID_PCM_S24LE,AV_CODEC_ID_EIA_608,AV_CODEC_ID_SMPTE_436M_ANC};
    *codec=0;
    for (size_t i=1;i<FF_ARRAY_ELEMS(ids);i++) if (id==ids[i]) { *codec=i; break; }
    *media=type==AVMEDIA_TYPE_VIDEO?1:type==AVMEDIA_TYPE_AUDIO?2:type==AVMEDIA_TYPE_DATA?3:0;
    *index=mux_track(track)->index;
    return true;
}
bool ff_vive_mxf_mux_video_props(uint64_t track,uint64_t *pix,uint64_t *an,uint64_t *ad,uint64_t *rn,uint64_t *rd,uint64_t *sn,uint64_t *sd,uint64_t *bits)
{
    AVStream *st=mux_track(track);
    *pix=!!av_pix_fmt_desc_get(st->codecpar->format);
    *an=st->avg_frame_rate.num; *ad=st->avg_frame_rate.den; *rn=st->r_frame_rate.num; *rd=st->r_frame_rate.den;
    *sn=st->codecpar->sample_aspect_ratio.num; *sd=st->codecpar->sample_aspect_ratio.den; *bits=(int)st->codecpar->bit_rate;
    return true;
}
bool ff_vive_mxf_mux_aspect(uint64_t track,uint64_t n,uint64_t d)
{
    AVStream *st=mux_track(track);
    mux_track_state(track)->aspect_ratio=av_mul_q(av_make_q(n,d),av_make_q(st->codecpar->width,st->codecpar->height));
    return true;
}
bool ff_vive_mxf_mux_set_timebase(uint64_t ctx,uint64_t track,uint64_t n,uint64_t d,uint64_t mode)
{
    MXFContext *m=mux_state(ctx); AVStream *st=mux_track(track);
    if (mode==2) m->time_base=st->time_base;
    else {
        if (mode==1) { m->time_base=av_make_q(n,d); m->content_package_rate=ff_mxf_get_content_package_rate(m->time_base); }
        avpriv_set_pts_info(st,64,n,d);
    }
    return true;
}
bool ff_vive_mxf_mux_video_desc(uint64_t ctx,uint64_t track,uint64_t bits,uint64_t closed,uint64_t cbr)
{
    MXFStreamContext *sc=mux_track_state(track);
    sc->picture_descriptor_key=&mxf_cdci_descriptor_key; sc->video_bit_rate=bits;
    if (closed) sc->seq_closed_gop=-1;
    if (cbr) mux_state(ctx)->cbr_index=1;
    return true;
}
bool ff_vive_mxf_mux_d10_desc(uint64_t track,uint64_t ul,uint64_t size)
{
    MXFStreamContext *sc=mux_track_state(track);
    sc->codec_ul=&mxf_d10_codec_uls[ul]; sc->container_ul=&mxf_d10_container_uls[ul];
    sc->index=INDEX_D10_VIDEO; sc->signal_standard=1; sc->frame_size=size;
    return true;
}
bool ff_vive_mxf_mux_copy_signal(uint64_t ctx,uint64_t track)
{ if (mux_state(ctx)->signal_standard>=0) mux_track_state(track)->signal_standard=mux_state(ctx)->signal_standard; return true; }
bool ff_vive_mxf_mux_audio_props(uint64_t track,uint64_t *hz,uint64_t *ch,uint64_t *bits)
{
    AVCodecParameters *p=mux_track(track)->codecpar;
    *hz=p->sample_rate; *ch=p->ch_layout.nb_channels; *bits=av_get_bits_per_sample(p->codec_id); return true;
}
bool ff_vive_mxf_mux_base(uint64_t ctx,uint64_t audio,uint64_t *n,uint64_t *d)
{
    AVRational q=audio ? av_inv_q(mux_state(ctx)->audio_edit_rate) : mux_state(ctx)->time_base;
    *n=q.num; *d=q.den; return true;
}
bool ff_vive_mxf_mux_audio_desc(uint64_t ctx,uint64_t track,uint64_t mode,uint64_t size)
{
    MXFContext *m=mux_state(ctx); MXFStreamContext *sc=mux_track_state(track);
    switch (mode) {
    case 0: m->slice_count=1; sc->frame_size=size; break;
    case 1: sc->index=INDEX_D10_AUDIO; sc->container_ul=mux_stream(ctx,0)->container_ul; sc->frame_size=size; break;
    case 2: m->edit_unit_byte_count=size; sc->index=INDEX_WAV; break;
    case 3: sc->index=INDEX_S436M; break;
    }
    return true;
}
bool ff_vive_mxf_mux_is_vanc(uint64_t track,uint64_t *v)
{
    const AVDictionaryEntry *e=av_dict_get(mux_track(track)->metadata,"data_type",NULL,0);
    *v=e && !strcmp(e->value,"vbi_vanc_smpte_436M"); return true;
}
bool ff_vive_mxf_mux_filter(uint64_t ctx,uint64_t track,uint64_t which,uint64_t *rc)
{
    MXFContext *m=mux_state(ctx);
    char args[64]="";
    if (which==0) snprintf(args,sizeof(args),"r=%d/%d",m->tc.rate.num,m->tc.rate.den);
    else if (m->time_base.num && m->time_base.den) snprintf(args,sizeof(args),"cdp_frame_rate=%d/%d",m->time_base.den,m->time_base.num);
    *rc=ff_stream_add_bitstream_filter(mux_track(track),which?"eia608_to_smpte436m":"pcm_rechunk",args); return true;
}
bool ff_vive_mxf_mux_find_label(uint64_t track,uint64_t *index)
{
    MXFStreamContext *sc=mux_track_state(track);
    if (sc->index==-1) sc->index=mxf_get_essence_container_ul_index(mux_track(track)->codecpar->codec_id);
    *index=sc->index; return true;
}
bool ff_vive_mxf_mux_set_label(uint64_t ctx,uint64_t track,uint64_t idx,uint64_t seq,uint64_t first,uint64_t avid)
{
    MXFStreamContext *sc=mux_track_state(track);
    if (!sc->codec_ul) sc->codec_ul=&mxf_essence_container_uls[idx].codec_ul;
    if (!sc->container_ul) sc->container_ul=&mxf_essence_container_uls[idx].container_ul;
    memcpy(sc->track_essence_element_key,mxf_essence_container_uls[idx].element_ul,15);
    sc->track_essence_element_key[15]=seq;
    if (avid) sc->track_essence_element_key[14]=6;
    PRINT_KEY(mux_format(ctx),"track essence element key",sc->track_essence_element_key);
    mux_state(ctx)->essence_container_count+=first;
    return true;
}
bool ff_vive_mxf_mux_key_index(uint64_t ctx,uint64_t i,uint64_t *idx) { *idx=mux_stream(ctx,i)->index; return true; }
bool ff_vive_mxf_mux_key_fields(uint64_t ctx,uint64_t i,uint64_t count,uint64_t *dv,uint64_t *raw,uint64_t *shifted)
{
    MXFStreamContext *sc=mux_stream(ctx,i); uint8_t *key=sc->track_essence_element_key;
    key[13]=count; *dv=!memcmp(key,mxf_essence_container_uls[INDEX_DV].element_ul,13);
    *raw=AV_RB32(key+12); *shifted=AV_RB32(key+13); return true;
}
bool ff_vive_mxf_mux_order(uint64_t ctx,uint64_t i,uint64_t order) { mux_stream(ctx,i)->order=order; return true; }
bool ff_vive_mxf_mux_init_comments(uint64_t ctx)
{ if (!av_dict_get(mux_format(ctx)->metadata,"comment_",NULL,AV_DICT_IGNORE_SUFFIX)) mux_state(ctx)->store_user_comments=0; return true; }
bool ff_vive_mxf_mux_single(uint64_t ctx) { mux_state(ctx)->essence_container_count=1; return true; }
bool ff_vive_mxf_mux_generate(uint64_t ctx) { mxf_gen_umid(mux_format(ctx)); return true; }
bool ff_vive_mxf_mux_finish(uint64_t ctx,uint64_t *rc)
{
    MXFContext *m=mux_state(ctx); int64_t stamp=0;
    if (ff_parse_creation_time_metadata(mux_format(ctx),&stamp,0)>0) m->timestamp=mxf_parse_timestamp(stamp);
    m->duration=-1; m->timecode_track=av_mallocz(sizeof(*m->timecode_track));
    if (!m->timecode_track) *rc=AVERROR(ENOMEM);
    else { m->timecode_track->priv_data=&m->timecode_track_priv; m->timecode_track->index=-1; *rc=0; }
    return true;
}
bool ff_vive_mxf_mux_admission_log(uint64_t ctx,uint64_t i,uint64_t which)
{
    static const char *const messages[]={
        "there must be exactly one stream for mxf opatom","there must be exactly one video stream and it must be the first one",
        "video stream require the codec pixel format to be set","error MXF D-10 only support MPEG-2 Video",
        "error MXF D-10 only support 30/40/50 mbit/s","only 48khz is implemented","MXF D-10 only support one audio track",
        "MXF D-10 only support 16 or 24 bits le audio","Only pcm_s16le and pcm_s24le audio codecs are implemented",
        "MXF OPAtom only supports single channel audio",NULL,"data track must be placed last",NULL};
    AVFormatContext *s=mux_format(ctx);
    if (which==10) av_log(s,AV_LOG_ERROR,"track %d: unsupported data type\n",(int)i);
    else if (which==12) av_log(s,AV_LOG_ERROR,"track %d: could not find essence container ul, codec not currently supported in container\n",(int)i);
    else av_log(s,AV_LOG_ERROR,"%s\n",messages[which]);
    return true;
}
bool ff_vive_mxf_mux_timecode_call(uint64_t ctx,uint64_t track,uint64_t n,uint64_t d,uint64_t *rc)
{ *rc=mxf_init_timecode(mux_format(ctx),mux_track(track),av_make_q(n,d)); return true; }
bool ff_vive_mxf_mux_rate(uint64_t n,uint64_t d,uint64_t *rate) { *rate=ff_mxf_get_content_package_rate(av_make_q(n,d)); return true; }
bool ff_vive_mxf_mux_tc_strict(uint64_t ctx,uint64_t *strict) { *strict=mux_format(ctx)->strict_std_compliance>FF_COMPLIANCE_UNOFFICIAL; return true; }
bool ff_vive_mxf_mux_unofficial(uint64_t ctx,uint64_t n,uint64_t d,uint64_t strict)
{
    if (strict) av_log(mux_format(ctx),AV_LOG_ERROR,"Unsupported frame rate %d/%d. Set -strict option to 'unofficial' or lower in order to allow it!\n",(int)d,(int)n);
    else av_log(mux_format(ctx),AV_LOG_WARNING,"Unofficial frame rate %d/%d.\n",(int)d,(int)n);
    return true;
}
bool ff_vive_mxf_mux_open_tc(uint64_t ctx,uint64_t track,uint64_t n,uint64_t d,uint64_t fps,uint64_t *rc)
{
    AVFormatContext *s=mux_format(ctx); MXFContext *m=mux_state(ctx); AVRational rate=av_make_q(d,n);
    const AVDictionaryEntry *t=av_dict_get(s->metadata,"timecode",NULL,0);
    m->timecode_base=fps;
    if (!t) t=av_dict_get(mux_track(track)->metadata,"timecode",NULL,0);
    *rc=t ? av_timecode_init_from_string(&m->tc,rate,t->value,s) : av_timecode_init(&m->tc,rate,0,0,s); return true;
}
bool ff_vive_mxf_mux_calendar(uint64_t seconds,uint64_t *ok,uint64_t *year,uint64_t *month,uint64_t *day,uint64_t *hour,uint64_t *minute,uint64_t *second)
{
    time_t value=(time_t)(int64_t)seconds; struct tm tm={0};
    *ok=!!gmtime_r(&value,&tm); *year=tm.tm_year+1900; *month=tm.tm_mon+1; *day=tm.tm_mday;
    *hour=tm.tm_hour; *minute=tm.tm_min; *second=tm.tm_sec; return true;
}
static uint64_t mux_timestamp(int64_t timestamp) { uint64_t v; av_assert0(vive_mxf_mux_timestamp(timestamp,&v)); return v; }
static void mux_gen_umid(AVFormatContext *s)
{
    MXFContext *m=s->priv_data; uint64_t instance;
    av_assert0(vive_mxf_mux_umid_seed(m->umid,sizeof(m->umid),av_get_random_seed(),&instance)); m->instance_number=instance;
}
static int mux_timecode(AVFormatContext *s,AVStream *st,AVRational tbc)
{ uint64_t rc; av_assert0(vive_mxf_mux_timecode((uintptr_t)s,(uintptr_t)st,tbc.num,tbc.den,&rc)); return (int)rc; }
static enum AVChromaLocation mux_chroma(AVFormatContext *s,AVStream *st)
{
    AVCodecParameters *p=st->codecpar; const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(p->format); uint64_t loc;
    int codec=p->codec_id==AV_CODEC_ID_MJPEG?1:p->codec_id==AV_CODEC_ID_MPEG1VIDEO?2:p->codec_id==AV_CODEC_ID_MPEG2VIDEO?3:0;
    av_assert0(vive_mxf_mux_chroma(p->chroma_location,d?d->log2_chroma_w:0,d?d->log2_chroma_h:0,p->field_order==AV_FIELD_UNKNOWN,p->field_order==AV_FIELD_PROGRESSIVE,codec,&loc)); return loc;
}
static int mux_init(AVFormatContext *s)
{
    uint8_t present[FF_ARRAY_ELEMS(mxf_essence_container_uls)]={0}; uint64_t rc;
    av_assert0(vive_mxf_mux_init((uintptr_t)s,present,sizeof(present),s->nb_streams,IS_OPATOM(s),IS_D10(s),!!(s->flags&AVFMT_FLAG_BITEXACT),AVERROR_PATCHWELCOME,&rc));
    return (int)rc;
}
