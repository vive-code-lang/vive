/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_input_open.h"

typedef struct {
    const OptionsContext *o;
    const char *filename;
    Scheduler *scheduler;
    Demuxer *d;
    AVFormatContext *ic;
    const AVInputFormat *format;
    AVDictionary *used, **probe_options;
    int auto_pmt;
} FFViveInput;
static FFViveInput *ffio(uint64_t job) { return (FFViveInput *)(uintptr_t)job; }
static float ffio_float(uint64_t bits) { uint32_t word=bits; float value;memcpy(&value,&word,4);return value; }
static double ffio_double(uint64_t bits) { double value;memcpy(&value,&bits,8);return value; }
static uint64_t ffio_float_bits(float x) { uint32_t word;memcpy(&word,&x,4);return word; }
static uint64_t ffio_double_bits(double x) { uint64_t word;memcpy(&word,&x,8);return word; }

bool ffio_allocate(uint64_t job,uint64_t *status)
{
    FFViveInput *j=ffio(job);j->d=demux_alloc();*status=j->d?0:(int64_t)AVERROR(ENOMEM);return true;
}
bool ffio_register(uint64_t job,uint64_t *status)
{
    FFViveInput *j=ffio(job);int rc=sch_add_demux(j->scheduler,input_thread,j->d);
    if(rc>=0)j->d->sch=j->scheduler;
    *status=(int64_t)rc;return true;
}
bool ffio_times(uint64_t job,uint64_t *start,uint64_t *eof,uint64_t *stop,uint64_t *duration)
{
    const OptionsContext *o=ffio(job)->o;
    *start=o->start_time;*eof=o->start_time_eof;*stop=o->stop_time;*duration=o->recording_time;return true;
}
bool ffio_message(uint64_t job,uint64_t event,uint64_t value)
{
    Demuxer *d=ffio(job)->d;
    switch(event) {
    case 0:av_log(d,AV_LOG_WARNING,"-t and -to cannot be used together; using -t.\n");break;
    case 1:av_log(d,AV_LOG_ERROR,"-to value smaller than -ss; aborting.\n");break;
    case 3:av_log(d,AV_LOG_FATAL,"could not find codec parameters\n");break;
    case 4:av_log(d,AV_LOG_WARNING,"Cannot use -ss and -sseof both, using -ss\n");break;
    case 5:av_log(d,AV_LOG_ERROR,"-sseof value must be negative; aborting\n");break;
    case 6:av_log(d,AV_LOG_WARNING,"-sseof value seeks to before start of file; ignored\n");break;
    case 7:av_log(d,AV_LOG_WARNING,"Cannot use -sseof, file duration not known\n");break;
    case 8:av_log(d,AV_LOG_WARNING,"could not seek to position %0.3f\n",(double)(int64_t)value/AV_TIME_BASE);break;
    case 9:av_log(d,AV_LOG_ERROR,"Option -readrate is %0.3f; it must be non-negative.\n",ffio_float(value));break;
    case 10:av_log(d,AV_LOG_WARNING,"Both -readrate and -re set. Using -readrate %0.3f.\n",ffio_float(value));break;
    case 11:av_log(d,AV_LOG_WARNING,"Option -readrate_initial_burst ignored since neither -readrate nor -re were given\n");break;
    case 12:av_log(d,AV_LOG_WARNING,"Option -readrate_catchup ignored since neither -readrate nor -re were given\n");break;
    case 13:av_log(d,AV_LOG_ERROR,"Option -readrate_initial_burst is %0.3f; it must be non-negative.\n",ffio_double(value));break;
    case 14:av_log(d,AV_LOG_ERROR,"Option -readrate_catchup is %0.3f; it must be at least equal to %0.3f.\n",ffio_float(value),d->readrate);break;
    }
    return true;
}
bool ffio_format(uint64_t job,uint64_t *status)
{
    FFViveInput *j=ffio(job);
    *status=0;
    if(j->o->format && !(j->format=av_find_input_format(j->o->format))){
        av_log(j->d,AV_LOG_FATAL,"Unknown input format: '%s'\n",j->o->format);*status=(int64_t)AVERROR(EINVAL);
    }
    return true;
}
bool ffio_context(uint64_t job,uint64_t *ready)
{
    FFViveInput *j=ffio(job);
    if(!strcmp(j->filename,"-"))j->filename="fd:";
    stdin_interaction &= strncmp(j->filename,"pipe:",5) && strcmp(j->filename,"fd:") && strcmp(j->filename,"/dev/stdin");
    j->ic=avformat_alloc_context();
    if(j->ic)j->ic->name=av_strdup(j->d->log_name);
    *ready=!!j->ic;return true;
}
bool ffio_option(uint64_t job,uint64_t kind)
{
    FFViveInput *j=ffio(job);const OptionsContext *o=j->o;
    const SpecifierOptList *const lists[]={&o->audio_sample_rate,&o->audio_channels,&o->audio_ch_layouts,&o->frame_rates,&o->frame_sizes,&o->frame_pix_fmts};
    static const char *const names[]={"sample_rate","ch_layout","ch_layout","framerate","video_size","pixel_format"};
    const SpecifierOptList *l=lists[kind];const char *key=names[kind];
    if(!l->nb_opt)return true;
    const SpecifierOpt *value=&l->opt[l->nb_opt-1];
    const AVClass *cls=j->format?j->format->priv_class:NULL;
    if(kind>=1 && kind<=3 && (!cls || !av_opt_find(&cls,key,NULL,0,AV_OPT_SEARCH_FAKE_OBJ)))return true;
    if(!kind)av_dict_set_int(&o->g->format_opts,key,value->u.i,0);
    else if(kind==1){
        char channels[32];
        snprintf(channels,sizeof(channels),"%dC",value->u.i);
        av_dict_set(&o->g->format_opts,key,channels,0);
    }else av_dict_set(&o->g->format_opts,key,value->u.str,0);
    return true;
}
bool ffio_codec(uint64_t job,uint64_t kind,uint64_t *status)
{
    FFViveInput *j=ffio(job);
    static const char letters[]={'v','a','d','s'};
    const AVCodec **const codec[]={&j->ic->video_codec,&j->ic->audio_codec,&j->ic->data_codec,&j->ic->subtitle_codec};
    enum AVCodecID *const id[]={&j->ic->video_codec_id,&j->ic->audio_codec_id,&j->ic->data_codec_id,&j->ic->subtitle_codec_id};
    const char *name=opt_match_per_type_str(&j->o->codec_names,letters[kind]);
    int rc=name?find_codec(NULL,name,(enum AVMediaType)kind,0,codec[kind]):0;
    if(rc>=0)*id[kind]=name?(*codec[kind])->id:AV_CODEC_ID_NONE;
    *status=(int64_t)rc;return true;
}
bool ffio_free_context(uint64_t job){ avformat_free_context(ffio(job)->ic);return true; }
bool ffio_open(uint64_t job,uint64_t *status)
{
    FFViveInput *j=ffio(job);AVDictionary **opts=&j->o->g->format_opts;
    j->ic->flags|=AVFMT_FLAG_NONBLOCK;
    if(j->o->bitexact)j->ic->flags|=AVFMT_FLAG_BITEXACT;
    j->ic->interrupt_callback=int_cb;
    j->auto_pmt=!av_dict_get(*opts,"scan_all_pmts",NULL,AV_DICT_MATCH_CASE);
    if(j->auto_pmt)av_dict_set(opts,"scan_all_pmts","1",AV_DICT_DONT_OVERWRITE);
    int rc=avformat_open_input(&j->ic,j->filename,j->format,opts);
    if(rc<0){
        if(rc!=AVERROR_EXIT)av_log(j->d,AV_LOG_ERROR,"Error opening input: %s\n",av_err2str(rc));
        if(rc==AVERROR_PROTOCOL_NOT_FOUND)av_log(j->d,AV_LOG_ERROR,"Did you mean file:%s?\n",j->filename);
    }else{
        j->d->f.ctx=j->ic;
        av_strlcat(j->d->log_name,"/",sizeof(j->d->log_name));
        av_strlcat(j->d->log_name,j->ic->iformat->name,sizeof(j->d->log_name));
        av_freep(&j->ic->name);j->ic->name=av_strdup(j->d->log_name);
    }
    *status=(int64_t)rc;return true;
}
bool ffio_check_options(uint64_t job,uint64_t *status)
{
    FFViveInput *j=ffio(job);AVDictionary **opts=&j->o->g->format_opts;
    if(j->auto_pmt)av_dict_set(opts,"scan_all_pmts",NULL,AV_DICT_MATCH_CASE);
    remove_avoptions(opts,j->o->g->codec_opts);*status=(int64_t)check_avoptions(*opts);return true;
}
bool ffio_counts(uint64_t job,uint64_t *streams,uint64_t *groups,uint64_t *attachments)
{
    FFViveInput *j=ffio(job);*streams=j->ic->nb_streams;*groups=j->ic->nb_stream_groups;*attachments=j->o->dump_attachment.nb_opt;return true;
}
bool ffio_decoder(uint64_t job,uint64_t i,uint64_t *status)
{
    FFViveInput *j=ffio(job);const AVCodec *dummy;
    *status=(int64_t)choose_decoder(j->o,&j->d->f,j->ic,j->ic->streams[i],HWACCEL_NONE,AV_HWDEVICE_TYPE_NONE,&dummy);return true;
}
bool ffio_wants_info(uint64_t job,uint64_t *yes){*yes=ffio(job)->o->find_stream_info;return true;}
bool ffio_info_options(uint64_t job,uint64_t *status){FFViveInput *j=ffio(job);*status=(int64_t)setup_find_stream_info_opts(j->ic,j->o->g->codec_opts,&j->probe_options);return true;}
bool ffio_info(uint64_t job,uint64_t *status){FFViveInput *j=ffio(job);*status=(int64_t)avformat_find_stream_info(j->ic,j->probe_options);return true;}
bool ffio_free_info(uint64_t job,uint64_t i){av_dict_free(&ffio(job)->probe_options[i]);return true;}
bool ffio_free_infos(uint64_t job){av_freep(&ffio(job)->probe_options);return true;}
bool ffio_clock(uint64_t job,uint64_t *origin,uint64_t *duration,uint64_t *absolute,uint64_t *seek_pts,uint64_t *copy,uint64_t *zero,uint64_t *offset)
{
    FFViveInput *j=ffio(job);*origin=j->ic->start_time;*duration=j->ic->duration;*absolute=j->o->seek_timestamp;*seek_pts=!!(j->ic->iformat->flags&AVFMT_SEEK_TO_PTS);
    *copy=!!copy_ts;*zero=!!start_at_zero;*offset=j->o->input_ts_offset;return true;
}
bool ffio_delayed(uint64_t job,uint64_t i,uint64_t *yes){*yes=!!ffio(job)->ic->streams[i]->codecpar->video_delay;return true;}
bool ffio_seek(uint64_t job,uint64_t ts,uint64_t *status){*status=(int64_t)avformat_seek_file(ffio(job)->ic,-1,INT64_MIN,(int64_t)ts,(int64_t)ts,0);return true;}
bool ffio_install(uint64_t job,uint64_t start,uint64_t duration,uint64_t offset)
{
    FFViveInput *j=ffio(job);Demuxer *d=j->d;InputFile *f=&d->f;
    f->start_time=(int64_t)start;d->recording_time=(int64_t)duration;f->input_sync_ref=j->o->input_sync_ref;f->input_ts_offset=j->o->input_ts_offset;f->ts_offset=(int64_t)offset;
    d->accurate_seek=j->o->accurate_seek;d->loop=j->o->loop;d->nb_streams_warn=j->ic->nb_streams;
    d->duration=(Timestamp){0,{1,1}};d->min_pts=d->max_pts=(Timestamp){AV_NOPTS_VALUE,{1,1}};return true;
}
bool ffio_rate(uint64_t job,uint64_t *rate,uint64_t *burst,uint64_t *catchup,uint64_t *rt)
{
    const OptionsContext *o=ffio(job)->o;*rate=ffio_float_bits(o->readrate);*burst=ffio_double_bits(o->readrate_initial_burst);
    *catchup=ffio_float_bits(o->readrate_catchup);*rt=o->rate_emu;return true;
}
bool ffio_default_catchup(uint64_t rate,uint64_t *value){*value=ffio_float_bits((float)(ffio_float(rate)*1.05));return true;}
bool ffio_rates(uint64_t job,uint64_t rate,uint64_t burst,uint64_t catchup)
{
    Demuxer *d=ffio(job)->d;d->readrate=ffio_float(rate);d->readrate_initial_burst=ffio_double(burst);d->readrate_catchup=ffio_float(catchup);return true;
}
bool ffio_add_stream(uint64_t job,uint64_t i,uint64_t *status){FFViveInput *j=ffio(job);*status=(int64_t)ist_add(j->o,j->d,j->ic->streams[i],&j->used);return true;}
bool ffio_add_group(uint64_t job,uint64_t i,uint64_t *status){FFViveInput *j=ffio(job);*status=(int64_t)istg_add(j->o,j->d,j->ic->stream_groups[i]);return true;}
bool ffio_dump(uint64_t job){FFViveInput *j=ffio(job);av_dump_format(j->ic,j->d->f.index,j->filename,0);return true;}
bool ffio_used(uint64_t job,uint64_t *code){FFViveInput *j=ffio(job);*code=(int64_t)check_avoptions_used(j->o->g->codec_opts,j->used,j->d,1);return true;}
bool ffio_free_used(uint64_t job){av_dict_free(&ffio(job)->used);return true;}
bool ffio_match(uint64_t job,uint64_t i,uint64_t s,uint64_t *matches)
{
    FFViveInput *j=ffio(job);InputStream *ist=j->d->f.streams[s];*matches=check_stream_specifier(j->ic,ist->st,j->o->dump_attachment.opt[i].specifier)==1;return true;
}
bool ffio_dump_attachment(uint64_t job,uint64_t i,uint64_t s,uint64_t *status)
{
    FFViveInput *j=ffio(job);*status=(int64_t)dump_attachment(j->d->f.streams[s],j->o->dump_attachment.opt[i].u.str);return true;
}
