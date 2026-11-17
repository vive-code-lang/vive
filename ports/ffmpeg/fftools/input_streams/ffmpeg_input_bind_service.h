/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_input_streams.h"
typedef struct {
    InputStream *ist;
    InputFilter *filter;
    const ViewSpecifier *vs;
    InputFilterOptions *options;
    SchedulerNode *source;
} FFViveInputBinding;
static FFViveInputBinding *ffib(uint64_t job) { return (FFViveInputBinding *)(uintptr_t)job; }
static DemuxStream *ffib_stream(uint64_t job) { return ds_from_ist(ffib(job)->ist); }
static Demuxer *ffib_file(uint64_t job) { return demuxer_from_ifile(ffib(job)->ist->file); }

bool ffib_info(uint64_t j,uint64_t *discard,uint64_t *dec,uint64_t *registered,uint64_t *opened,uint64_t *kind)
{
    DemuxStream *ds=ffib_stream(j);InputStream *s=&ds->ist;
    *discard=s->user_set_discard==AVDISCARD_ALL;*dec=!!s->dec;*registered=ds->sch_idx_stream>=0;
    *opened=ds->sch_idx_dec>=0;*kind=(int64_t)s->par->codec_type;return true;
}
bool ffib_error(uint64_t j,uint64_t reason,uint64_t request)
{
    InputStream *s=ffib(j)->ist;
    if(!reason)av_log(s,AV_LOG_ERROR,"Cannot %s a disabled input stream\n",request?"decode":"streamcopy");
    else av_log(s,AV_LOG_ERROR,"Decoding requested, but no decoder found for: %s\n",avcodec_get_name(s->par->codec_id));
    return true;
}
bool ffib_register(uint64_t j,uint64_t *status)
{
    Demuxer *d=ffib_file(j);int rc=sch_add_demux_stream(d->sch,d->f.index);
    if(rc>=0)ffib_stream(j)->sch_idx_stream=rc;
    *status=(int64_t)rc;return true;
}
bool ffib_enable(uint64_t j,uint64_t request)
{
    DemuxStream *ds=ffib_stream(j);
    if(ds->discard){ds->discard=0;ffib_file(j)->nb_streams_used++;}
    ds->ist.st->discard=ds->ist.user_set_discard;ds->decoding_needed|=request;ds->streamcopy_needed|=!request;
    return true;
}
bool ffib_wall(uint64_t j,uint64_t *status,uint64_t *enabled)
{
    int64_t v=0;*status=(int64_t)av_opt_get_int(ffib_file(j)->f.ctx,"use_wallclock_as_timestamps",0,&v);*enabled=!!v;return true;
}
bool ffib_flags(uint64_t j,uint64_t *no_time,uint64_t *end,uint64_t *fix,uint64_t *top,uint64_t *forced)
{
    Demuxer *d=ffib_file(j);InputStream *s=ffib(j)->ist;
    *no_time=!!(d->f.ctx->iformat->flags&AVFMT_NOTIMESTAMPS);*end=d->loop && s->st->codecpar->codec_type==AVMEDIA_TYPE_AUDIO;
    *fix=!!s->fix_sub_duration;*forced=!!s->framerate.num;*top=0;
#if FFMPEG_OPT_TOP
    *top=s->top_field_first>=0;
#endif
    return true;
}
bool ffib_set_flags(uint64_t j,uint64_t unreliable,uint64_t end,uint64_t fix,uint64_t top,uint64_t forced)
{
    DemuxStream *ds=ffib_stream(j);InputStream *s=&ds->ist;
    ds->dec_opts.flags|=fix*DECODER_FLAG_FIX_SUB_DURATION|unreliable*DECODER_FLAG_TS_UNRELIABLE|
                        end*DECODER_FLAG_SEND_END_TS|forced*DECODER_FLAG_FRAMERATE_FORCED;
#if FFMPEG_OPT_TOP
    ds->dec_opts.flags|=top*DECODER_FLAG_TOP_FIELD_FIRST;
#endif
    ds->dec_opts.framerate=forced?s->framerate:s->st->avg_frame_rate;return true;
}
bool ffib_dvb(uint64_t j,uint64_t *dvb,uint64_t *out,uint64_t *filter)
{
    DemuxStream *s=ffib_stream(j);*dvb=s->ist.dec->id==AV_CODEC_ID_DVB_SUBTITLE;
    *out=!!(s->decoding_needed&DECODING_FOR_OST);*filter=!!(s->decoding_needed&DECODING_FOR_FILTER);return true;
}
bool ffib_set_dvb(uint64_t j,uint64_t warn)
{
    DemuxStream *s=ffib_stream(j);av_dict_set(&s->decoder_opts,"compute_edt","1",AV_DICT_DONT_OVERWRITE);
    if(warn)av_log(&s->ist,AV_LOG_WARNING,"Warning using DVB subtitles for filtering and output at the same time is not fully supported, also see -compute_edt [0|1]\n");return true;
}
bool ffib_decoder(uint64_t j,uint64_t *status)
{
    DemuxStream *ds=ffib_stream(j);InputStream *s=&ds->ist;
    snprintf(ds->dec_name,sizeof(ds->dec_name),"%d:%d",s->file->index,s->index);
    ds->dec_opts.name=ds->dec_name;ds->dec_opts.codec=s->dec;ds->dec_opts.par=s->par;ds->dec_opts.log_parent=s;
    ds->decoded_params=av_frame_alloc();
    int rc=ds->decoded_params?dec_init(&s->decoder,ffib_file(j)->sch,&ds->decoder_opts,&ds->dec_opts,ds->decoded_params):AVERROR(ENOMEM);
    if(rc>=0)ds->sch_idx_dec=rc;
    *status=(int64_t)rc;return true;
}
bool ffib_connect(uint64_t j,uint64_t *status)
{
    Demuxer *d=ffib_file(j);DemuxStream *ds=ffib_stream(j);
    *status=(int64_t)sch_connect(d->sch,SCH_DSTREAM(d->f.index,ds->sch_idx_stream),SCH_DEC_IN(ds->sch_idx_dec));return true;
}
bool ffib_audio(uint64_t j){ffib_file(j)->have_audio_dec=1;return true;}
bool ffib_view(uint64_t j,uint64_t *status){FFViveInputBinding *b=ffib(j);*status=(int64_t)dec_request_view(b->ist->decoder,b->vs,b->source);return true;}
bool ffib_node(uint64_t j,uint64_t decode)
{
    DemuxStream *ds=ffib_stream(j);*ffib(j)->source=decode?SCH_DEC_OUT(ds->sch_idx_dec,0):SCH_DSTREAM(ffib_file(j)->f.index,ds->sch_idx_stream);return true;
}
bool ffib_filter_use(uint64_t j,uint64_t simple,uint64_t *status)
{
    FFViveInputBinding *b=ffib(j);
    *status=(int64_t)ist_use(b->ist,simple?DECODING_FOR_OST:DECODING_FOR_FILTER,b->vs,b->source);return true;
}
bool ffib_filter_add(uint64_t j,uint64_t *status)
{
    FFViveInputBinding *b=ffib(j);InputStream *s=b->ist;int rc=GROW_ARRAY(s->filters,s->nb_filters);
    if(rc>=0)s->filters[s->nb_filters-1]=b->filter;
    *status=(int64_t)rc;return true;
}
bool ffib_type(uint64_t j,uint64_t *kind){*kind=(int64_t)ffib(j)->ist->par->codec_type;return true;}
bool ffib_video_rate(uint64_t j,uint64_t *forced){AVRational r=ffib(j)->ist->framerate;*forced=r.num>0&&r.den>0;return true;}
bool ffib_set_rate(uint64_t j,uint64_t forced)
{
    FFViveInputBinding *b=ffib(j);
    b->options->framerate=forced?b->ist->framerate:av_guess_frame_rate(ffib_file(j)->f.ctx,b->ist->st,NULL);
    if(forced)b->options->flags|=IFILTER_FLAG_CFR;
    return true;
}
bool ffib_crop(uint64_t j,uint64_t *present,uint64_t *mode,uint64_t *top,uint64_t *bottom,uint64_t *left,uint64_t *right)
{
    const AVCodecParameters *p=ffib(j)->ist->par;
    const AVPacketSideData *sd=av_packet_side_data_get(p->coded_side_data,p->nb_coded_side_data,AV_PKT_DATA_FRAME_CROPPING);
    *present=sd&&sd->size>=4*sizeof(uint32_t);*mode=ffib_stream(j)->apply_cropping;
    *top=*present?AV_RL32(sd->data):0;*bottom=*present?AV_RL32(sd->data+4):0;
    *left=*present?AV_RL32(sd->data+8):0;*right=*present?AV_RL32(sd->data+12):0;return true;
}
bool ffib_save_crop(uint64_t j,uint64_t top,uint64_t bottom,uint64_t left,uint64_t right,uint64_t active)
{
    InputFilterOptions *o=ffib(j)->options;o->crop_top=top;o->crop_bottom=bottom;o->crop_left=left;o->crop_right=right;
    if(active)o->flags|=IFILTER_FLAG_CROP;
    return true;
}
bool ffib_canvas(uint64_t j,uint64_t *w,uint64_t *h,uint64_t *count)
{
    FFViveInputBinding *b=ffib(j);*w=b->ist->par->width;*h=b->ist->par->height;*count=ffib_file(j)->f.nb_streams;return true;
}
bool ffib_geometry(uint64_t j,uint64_t i,uint64_t *type,uint64_t *w,uint64_t *h)
{
    const AVCodecParameters *p=ffib_file(j)->f.streams[i]->par;*type=(int64_t)p->codec_type;*w=p->width;*h=p->height;return true;
}
bool ffib_save_canvas(uint64_t j,uint64_t w,uint64_t h,uint64_t *status)
{
    Demuxer *d=ffib_file(j);InputFilterOptions *o=ffib(j)->options;o->sub2video_width=w;o->sub2video_height=h;
    if(!d->pkt_heartbeat)d->pkt_heartbeat=av_packet_alloc();
    if(d->pkt_heartbeat)ffib_stream(j)->have_sub2video=1;
    *status=d->pkt_heartbeat?0:(int64_t)AVERROR(ENOMEM);return true;
}
bool ffib_fallback(uint64_t j,uint64_t *status)
{
    FFViveInputBinding *b=ffib(j);AVFrame *from=ffib_stream(j)->decoded_params,*to=b->options->fallback;
    int rc=av_frame_copy_props(to,from);
    if(rc>=0){to->format=from->format;to->width=from->width;to->height=from->height;rc=av_channel_layout_copy(&to->ch_layout,&from->ch_layout);}
    *status=(int64_t)rc;return true;
}
bool ffib_trim(uint64_t j,uint64_t *copy,uint64_t *zero,uint64_t *start,uint64_t *origin,uint64_t *accurate,uint64_t *end)
{
    Demuxer *d=ffib_file(j);*copy=!!copy_ts;*zero=!!start_at_zero;*start=d->f.start_time;*origin=d->f.ctx->start_time;
    *accurate=!!d->accurate_seek;*end=d->recording_time;return true;
}
bool ffib_filter_options(uint64_t j,uint64_t start,uint64_t end,uint64_t *status)
{
    DemuxStream *ds=ffib_stream(j);InputFilterOptions *o=ffib(j)->options;o->trim_start_us=(int64_t)start;o->trim_end_us=(int64_t)end;
    o->name=av_strdup(ds->dec_name);
    if(!o->name){*status=(int64_t)AVERROR(ENOMEM);return true;}
    o->flags|=!!ds->autorotate*IFILTER_FLAG_AUTOROTATE|!!ds->reinit_filters*IFILTER_FLAG_REINIT|!!ds->drop_changed*IFILTER_FLAG_DROPCHANGED;
    *status=0;return true;
}
