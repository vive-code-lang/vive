/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_command_data.h"

typedef struct {
    AVBufferRef *src;
    AVBufferRef **dst;
    FrameData *data;
} FFDataJob;
typedef struct {
    const AVDictionary *options, *used;
    const AVDictionaryEntry *entry;
    const AVOption *option;
    void *logctx;
    int decode;
} FFUsedOptions;
static void frame_data_free(void *opaque, uint8_t *data);
static FFDataJob *ffcd(uint64_t job) { return (FFDataJob *)(uintptr_t)job; }
bool ffcd_files(uint64_t direction,uint64_t *n){*n=direction?nb_output_files:nb_input_files;return true;}
bool ffcd_streams(uint64_t direction,uint64_t f,uint64_t *n){*n=direction?output_files[f]->nb_streams:input_files[f]->nb_streams;return true;}
bool ffcd_stream(uint64_t direction,uint64_t f,uint64_t i,uint64_t *ptr){*ptr=direction?(uintptr_t)output_files[f]->streams[i]:(uintptr_t)input_files[f]->streams[i];return true;}
bool ffcd_existing(uint64_t j,uint64_t *exists,uint64_t *writable)
{
    AVBufferRef *src=ffcd(j)->src;*exists=!!src;*writable=src&&av_buffer_is_writable(src);return true;
}
bool ffcd_data(uint64_t j,uint64_t *ready){FFDataJob *s=ffcd(j);s->data=av_mallocz(sizeof(*s->data));*ready=!!s->data;return true;}
bool ffcd_ref(uint64_t j,uint64_t *ready){FFDataJob *s=ffcd(j);*s->dst=av_buffer_create((uint8_t*)s->data,sizeof(*s->data),frame_data_free,NULL,0);*ready=!!*s->dst;return true;}
bool ffcd_free_data(uint64_t j){av_freep(&ffcd(j)->data);return true;}
bool ffcd_unref_source(uint64_t j){av_buffer_unref(&ffcd(j)->src);return true;}
bool ffcd_unref_dest(uint64_t j){av_buffer_unref(ffcd(j)->dst);return true;}
bool ffcd_copy(uint64_t j,uint64_t *encoder,uint64_t *side)
{
    FFDataJob *s=ffcd(j);const FrameData *src=(const FrameData*)s->src->data;FrameData *dst=s->data;
    memcpy(dst,src,sizeof(*dst));dst->par_enc=NULL;dst->side_data=NULL;dst->nb_side_data=0;
    *encoder=!!src->par_enc;*side=!!src->nb_side_data;return true;
}
bool ffcd_clone_encoder(uint64_t j,uint64_t *result)
{
    FFDataJob *s=ffcd(j);const FrameData *src=(const FrameData*)s->src->data;
    s->data->par_enc=avcodec_parameters_alloc();
    *result=s->data->par_enc?(int64_t)avcodec_parameters_copy(s->data->par_enc,src->par_enc):(int64_t)AVERROR(ENOMEM);return true;
}
bool ffcd_clone_side(uint64_t j,uint64_t *result)
{
    FFDataJob *s=ffcd(j);const FrameData *src=(const FrameData*)s->src->data;
    *result=(int64_t)clone_side_data(&s->data->side_data,&s->data->nb_side_data,src->side_data,src->nb_side_data,0);return true;
}
bool ffcd_defaults(uint64_t j,uint64_t *n)
{
    FrameData *d=ffcd(j)->data;d->dec.frame_num=UINT64_MAX;d->dec.pts=AV_NOPTS_VALUE;*n=FF_ARRAY_ELEMS(d->wallclock);return true;
}
bool ffcd_clock(uint64_t j,uint64_t i){ffcd(j)->data->wallclock[i]=INT64_MIN;return true;}
bool ffcd_next_option(uint64_t job,uint64_t *exists,uint64_t *used)
{
    FFUsedOptions *j=(void*)(uintptr_t)job;j->entry=av_dict_iterate(j->options,j->entry);*exists=!!j->entry;
    *used=j->entry&&av_dict_get(j->used,j->entry->key,NULL,0);return true;
}
bool ffcd_option_info(uint64_t job,uint64_t *status,uint64_t *codec,uint64_t *format,uint64_t *valid)
{
    FFUsedOptions *j=(void*)(uintptr_t)job;const AVClass *c=avcodec_get_class(),*f=avformat_get_class();
    char *name=av_strdup(j->entry->key);*status=0;*codec=*format=*valid=0;
    if(!name){*status=(int64_t)AVERROR(ENOMEM);return true;}
    char *p=strchr(name,':');if(p)*p=0;
    j->option=av_opt_find(&c,name,NULL,0,AV_OPT_SEARCH_CHILDREN|AV_OPT_SEARCH_FAKE_OBJ);
    *codec=!!j->option;
    *format=!!av_opt_find(&f,name,NULL,0,AV_OPT_SEARCH_CHILDREN|AV_OPT_SEARCH_FAKE_OBJ);
    *valid=j->option&&!!(j->option->flags & (j->decode?AV_OPT_FLAG_DECODING_PARAM:AV_OPT_FLAG_ENCODING_PARAM));
    av_free(name);return true;
}
bool ffcd_option_message(uint64_t job,uint64_t incorrect)
{
    FFUsedOptions *j=(void*)(uintptr_t)job;const char *help=j->option->help?j->option->help:"";
    if(incorrect)av_log(j->logctx,AV_LOG_ERROR,"Codec AVOption %s (%s) is not a %s option.\n",j->entry->key,help,j->decode?"decoding":"encoding");
    else av_log(j->logctx,AV_LOG_WARNING,"Codec AVOption %s (%s) has not been used for any stream. The most likely reason is either wrong type (e.g. a video option with no video streams) or that it is a private option of some decoder which was not actually used for any stream.\n",j->entry->key,help);
    return true;
}
bool ffcd_report_flags(uint64_t *graph,uint64_t *benchmark,uint64_t *signal,uint64_t *started)
{
    *graph=(print_graphs||print_graphs_file)&&nb_output_files>0;*benchmark=!!do_benchmark;*signal=received_sigterm;*started=atomic_load(&transcode_init_done);return true;
}
bool ffcd_show_graph(void){print_filtergraphs(filtergraphs,nb_filtergraphs,input_files,nb_input_files,output_files,nb_output_files);return true;}
bool ffcd_peak(void){av_log(NULL,AV_LOG_INFO,"bench: maxrss=%"PRId64"KiB\n",getmaxrss()/1024);return true;}
bool ffcd_resource_count(uint64_t kind,uint64_t *count)
{
    *count=kind==0?nb_filtergraphs:kind==1?nb_output_files:kind==2?nb_input_files:nb_decoders;return true;
}
bool ffcd_free_element(uint64_t kind,uint64_t i)
{
    switch(kind){case 0:fg_free(&filtergraphs[i]);break;case 1:of_free(&output_files[i]);break;
                 case 2:ifile_close(&input_files[i]);break;case 3:dec_free(&decoders[i]);break;}return true;
}
bool ffcd_free_array(uint64_t kind){if(!kind)av_freep(&filtergraphs);else av_freep(&decoders);return true;}
bool ffcd_process_close(void)
{
    if(vstats_file&&fclose(vstats_file))av_log(NULL,AV_LOG_ERROR,"Error closing vstats file, loss of information possible: %s\n",av_err2str(AVERROR(errno)));
    av_freep(&vstats_filename);of_enc_stats_close();hw_device_free_all();av_freep(&filter_nbthreads);
    av_freep(&print_graphs_file);av_freep(&print_graphs_format);av_freep(&input_files);av_freep(&output_files);
    uninit_opts();avformat_network_deinit();return true;
}
bool ffcd_exit_message(uint64_t signal)
{
    if(signal)av_log(NULL,AV_LOG_INFO,"Exiting normally, received signal %d.\n",(int)received_sigterm);
    else av_log(NULL,AV_LOG_INFO,"Conversion failed!\n");
    return true;
}
bool ffcd_terminal(void){term_exit();ffmpeg_exited=1;return true;}
