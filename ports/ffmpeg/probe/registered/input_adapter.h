/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_INPUT_ADAPTER_H
#define FFPROBE_VIVE_INPUT_ADAPTER_H
#include <input_api.h>

typedef struct FFViveProbeInput {
    InputFile *file;
    const char *filename, *alias;
    AVFormatContext *format;
    AVDictionary **discovery;
    AVDictionary *local;
} FFViveProbeInput;

static FFViveProbeInput *ff_input(uint64_t io) { return (FFViveProbeInput *)(uintptr_t)io; }
static AVDictionary **ff_input_dict(uint64_t slot) { return (AVDictionary **)(uintptr_t)slot; }
static const char *ff_input_text(uint64_t address) { return (const char *)(uintptr_t)address; }

bool ff_vive_input_alloc(uint64_t io, uint64_t *ok)
{ FFViveProbeInput *p=ff_input(io); p->format=avformat_alloc_context(); *ok=p->format!=NULL; return true; }
bool ff_vive_input_abandon(uint64_t io)
{ avformat_free_context(ff_input(io)->format); return true; }
bool ff_vive_input_decoder_name(uint64_t media, uint64_t *name)
{
    const char *names[] = { video_codec_name, audio_codec_name, data_codec_name, subtitle_codec_name };
    *name=(uintptr_t)names[media]; return true;
}
bool ff_vive_input_by_name(uint64_t name, uint64_t *codec)
{ *codec=(uintptr_t)avcodec_find_decoder_by_name(ff_input_text(name)); return true; }

static const AVCodec **ff_input_codec(AVFormatContext *s,uint64_t media)
{
    const AVCodec **slots[]={ &s->video_codec, &s->audio_codec, &s->data_codec, &s->subtitle_codec };
    return slots[media];
}
bool ff_vive_input_set_codec(uint64_t io,uint64_t media,uint64_t codec)
{ *ff_input_codec(ff_input(io)->format,media)=(const AVCodec *)(uintptr_t)codec; return true; }
bool ff_vive_input_forced(uint64_t io,uint64_t media,uint64_t *codec)
{ *codec=(uintptr_t)*ff_input_codec(ff_input(io)->format,media); return true; }
bool ff_vive_input_missing_name(uint64_t name)
{ av_log(NULL,AV_LOG_ERROR,"No codec could be found with name '%s'\n",ff_input_text(name));return true; }
bool ff_vive_input_by_id(uint64_t id,uint64_t *codec)
{ *codec=(uintptr_t)avcodec_find_decoder((enum AVCodecID)id); return true; }
bool ff_vive_input_missing_probe(uint64_t index)
{ av_log(NULL,AV_LOG_WARNING,"Failed to probe codec for input stream %d\n",(int)index); return true; }
bool ff_vive_input_unsupported(uint64_t id,uint64_t index)
{ av_log(NULL,AV_LOG_WARNING,"Unsupported codec with id %d for input stream %d\n",(int)id,(int)index); return true; }

bool ff_vive_input_dictionaries(uint64_t io,uint64_t *format,uint64_t *global,uint64_t *local)
{
    *format=(uintptr_t)&format_opts; *global=(uintptr_t)&codec_opts; *local=(uintptr_t)&ff_input(io)->local;
    return true;
}
bool ff_vive_input_present(uint64_t slot,const uint8_t *key,size_t size,uint64_t *yes)
{ *yes=av_dict_get(*ff_input_dict(slot),(const char *)key,NULL,AV_DICT_MATCH_CASE)!=NULL; return true; }
bool ff_vive_input_default(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn)
{ av_dict_set(ff_input_dict(slot),(const char *)key,(const char *)value,AV_DICT_DONT_OVERWRITE);return true; }
bool ff_vive_input_replace(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn)
{ av_dict_set(ff_input_dict(slot),(const char *)key,(const char *)value,0);return true; }
bool ff_vive_input_multi(uint64_t slot,const uint8_t *key,size_t kn,const uint8_t *value,size_t vn)
{ av_dict_set(ff_input_dict(slot),(const char *)key,(const char *)value,AV_DICT_MULTIKEY);return true; }
bool ff_vive_input_remove(uint64_t slot,const uint8_t *key,size_t size)
{ av_dict_set(ff_input_dict(slot),(const char *)key,NULL,AV_DICT_MATCH_CASE);return true; }
bool ff_vive_input_next(uint64_t slot,uint64_t previous,uint64_t *next,uint64_t *key,uint64_t *value)
{
    const AVDictionaryEntry *e=av_dict_iterate(*ff_input_dict(slot),(const AVDictionaryEntry *)(uintptr_t)previous);
    *next=(uintptr_t)e; *key=e?(uintptr_t)e->key:0; *value=e?(uintptr_t)e->value:0; return true;
}
bool ff_vive_input_copy(uint64_t slot,uint64_t key,uint64_t val)
{ av_dict_set(ff_input_dict(slot),ff_input_text(key),ff_input_text(val),0);return true; }
bool ff_vive_input_free_dict(uint64_t slot) { av_dict_free(ff_input_dict(slot)); return true; }
bool ff_vive_input_delimiter(uint64_t key,uint64_t *colon)
{ *colon=(uintptr_t)strchr(ff_input_text(key),':'); return true; }
bool ff_vive_input_set_byte(uint64_t p,uint64_t byte)
{ *(char *)(uintptr_t)p=(char)byte;return true; }
bool ff_vive_input_first_byte(uint64_t key,uint64_t *byte)
{ *byte=*(const uint8_t *)(uintptr_t)key;return true; }
bool ff_vive_input_specifier(uint64_t io,uint64_t i,uint64_t spec,uint64_t *status)
{
    AVFormatContext *s=ff_input(io)->format;
    *status=(int64_t)check_stream_specifier(s,s->streams[i],ff_input_text(spec));return true;
}
bool ff_vive_input_option_flags(uint64_t io,uint64_t *base,uint64_t *video,uint64_t *audio,uint64_t *subtitle)
{
    *base=ff_input(io)->format->oformat?AV_OPT_FLAG_ENCODING_PARAM:AV_OPT_FLAG_DECODING_PARAM;
    *video=AV_OPT_FLAG_VIDEO_PARAM;*audio=AV_OPT_FLAG_AUDIO_PARAM;*subtitle=AV_OPT_FLAG_SUBTITLE_PARAM;return true;
}
bool ff_vive_input_classes(uint64_t codec,uint64_t *general,uint64_t *specific)
{
    const AVCodec *c=(const AVCodec *)(uintptr_t)codec;
    *general=(uintptr_t)avcodec_get_class();*specific=c?(uintptr_t)c->priv_class:0;return true;
}
bool ff_vive_input_option(uint64_t cls,uint64_t key,uint64_t flags,uint64_t *yes)
{
    const AVClass *c=(const AVClass *)(uintptr_t)cls;
    *yes=av_opt_find(&c,ff_input_text(key),NULL,(int)flags,AV_OPT_SEARCH_FAKE_OBJ)!=NULL;
    return true;
}

bool ff_vive_input_open_format(uint64_t io,uint64_t *status)
{
    FFViveProbeInput *p=ff_input(io);
    *status=(int64_t)avformat_open_input(&p->format,p->filename,iformat,&format_opts);return true;
}
bool ff_vive_input_error(uint64_t io,uint64_t status)
{ print_error(ff_input(io)->filename,(int)status);return true; }
bool ff_vive_input_rename(uint64_t io)
{
    FFViveProbeInput *p=ff_input(io);
    av_freep(&p->format->url); p->format->url=av_strdup(p->alias);return true;
}
bool ff_vive_input_publish(uint64_t io)
{ FFViveProbeInput *p=ff_input(io);p->file->fmt_ctx=p->format;return true; }
bool ff_vive_input_skipped(uint64_t key)
{ av_log(NULL,AV_LOG_WARNING,"Option %s skipped - not known to demuxer.\n",ff_input_text(key));return true; }
bool ff_vive_input_count(uint64_t io,uint64_t *n) { *n=ff_input(io)->format->nb_streams;return true; }
bool ff_vive_input_discovery_slots(uint64_t io,uint64_t n,uint64_t *ok)
{
    FFViveProbeInput *p=ff_input(io);p->discovery=av_calloc(n,sizeof(*p->discovery));*ok=p->discovery!=NULL;return true;
}
bool ff_vive_input_discovery_slot(uint64_t io,uint64_t i,uint64_t *slot)
{ *slot=(uintptr_t)&ff_input(io)->discovery[i]; return true; }
bool ff_vive_input_free_discovery(uint64_t io) { av_freep(&ff_input(io)->discovery);return true; }
bool ff_vive_input_discover(uint64_t io,uint64_t *status)
{
    FFViveProbeInput *p=ff_input(io);*status=(int64_t)avformat_find_stream_info(p->format,p->discovery);return true;
}
bool ff_vive_input_dump(uint64_t io)
{ FFViveProbeInput *p=ff_input(io);av_dump_format(p->format,0,p->filename,0);return true; }
bool ff_vive_input_allocate_streams(uint64_t io,uint64_t n,uint64_t *ok)
{
    InputFile *file=ff_input(io)->file;
    file->streams=av_calloc(n,sizeof(*file->streams));*ok=file->streams!=NULL;
    if (file->streams) file->nb_streams=n;
    return true;
}
bool ff_vive_input_bind_stream(uint64_t io,uint64_t i)
{
    FFViveProbeInput *p=ff_input(io);p->file->streams[i].st=p->format->streams[i];return true;
}
bool ff_vive_input_describe(uint64_t io,uint64_t i,uint64_t *media,uint64_t *id,uint64_t *index,uint64_t *probing)
{
    AVStream *s=ff_input(io)->format->streams[i];
    *media=s->codecpar->codec_type;*id=s->codecpar->codec_id;*index=s->index;*probing=s->codecpar->codec_id==AV_CODEC_ID_PROBE;return true;
}
bool ff_vive_input_allocate_decoder(uint64_t io,uint64_t i,uint64_t codec,uint64_t *ok)
{
    InputStream *s=&ff_input(io)->file->streams[i];s->dec_ctx=avcodec_alloc_context3((const AVCodec *)(uintptr_t)codec);
    *ok=s->dec_ctx!=NULL;return true;
}
bool ff_vive_input_parameters(uint64_t io,uint64_t i,uint64_t *status)
{
    InputStream *s=&ff_input(io)->file->streams[i];
    *status=(int64_t)avcodec_parameters_to_context(s->dec_ctx,s->st->codecpar);return true;
}
bool ff_vive_input_packet_time_base(uint64_t io,uint64_t i)
{ InputStream *s=&ff_input(io)->file->streams[i];s->dec_ctx->pkt_timebase=s->st->time_base;return true; }
bool ff_vive_input_open_decoder(uint64_t io,uint64_t i,uint64_t codec,uint64_t *status)
{
    FFViveProbeInput *p=ff_input(io);
    *status=(int64_t)avcodec_open2(p->file->streams[i].dec_ctx,(const AVCodec *)(uintptr_t)codec,&p->local);
    return true;
}
bool ff_vive_input_cannot_open(uint64_t index)
{ av_log(NULL,AV_LOG_WARNING,"Could not open codec for input stream %d\n",(int)index);return true; }
bool ff_vive_input_unused(uint64_t key,uint64_t index)
{ av_log(NULL,AV_LOG_ERROR,"Option %s for input stream %d not found\n",ff_input_text(key),(int)index);return true; }
bool ff_vive_input_free_decoder(uint64_t file,uint64_t i)
{ avcodec_free_context(&((InputFile *)(uintptr_t)file)->streams[i].dec_ctx);return true; }
bool ff_vive_input_free_streams(uint64_t file)
{
    InputFile *p=(InputFile *)(uintptr_t)file;av_freep(&p->streams);p->nb_streams=0;return true;
}
bool ff_vive_input_close_format(uint64_t file)
{ avformat_close_input(&((InputFile *)(uintptr_t)file)->fmt_ctx);return true; }

static int ff_vive_open_input(InputFile *file,const char *filename,const char *alias)
{
    FFViveProbeInput p={.file=file,.filename=filename,.alias=alias};
    uint64_t status,fatal;
    av_assert0(vive_ffprobe_input_open((uintptr_t)&p,alias!=NULL,find_stream_info,do_show_log,
                                      (int64_t)AVERROR(ENOMEM),(int64_t)AVERROR(EINVAL),
                                      (int64_t)AVERROR_OPTION_NOT_FOUND,&status,&fatal));
    av_dict_free(&p.local);
    if (fatal) exit(1);
    return (int64_t)status;
}
#endif
