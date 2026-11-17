/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c, Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_FILTERGRAPH_BRIDGE
#define VIVE_FFPLAY_FILTERGRAPH_BRIDGE
#include "vive_ffplay_filtergraph.h"
#include "ffplay_filtergraph_abi.h"
#include "libavutil/intfloat.h"

typedef struct FFPlayVideoFilter {
    AVFilterGraph *graph;
    VideoState *state;
    AVFrame *frame;
    AVCodecParameters *codec;
    AVRational rate;
    enum AVPixelFormat formats[FF_ARRAY_ELEMS(sdl_texture_format_map)];
    char scale_options[512];
} FFPlayVideoFilter;
#define VF_PTR(type,h) ((type *)(uintptr_t)(h))
#define VF_JOB(h) VF_PTR(FFPlayVideoFilter,h)

bool ffplay_graph_count(uint64_t g,uint64_t *n) { *n=VF_PTR(AVFilterGraph,g)->nb_filters;return true; }
bool ffplay_graph_endpoint_new(uint64_t *out) { *out=(uintptr_t)avfilter_inout_alloc();return true; }
bool ffplay_graph_endpoint_bind(uint64_t h,uint64_t filter,uint64_t source) {
    AVFilterInOut *e=VF_PTR(AVFilterInOut,h);static const char *const names[]={"out","in"};
    e->name=av_strdup(names[source]);e->filter_ctx=VF_PTR(AVFilterContext,filter);e->pad_idx=0;e->next=NULL;
    return true;
}
bool ffplay_graph_parse(uint64_t g,uint64_t text,uint64_t input,uint64_t output,uint64_t *rc,uint64_t *new_in,uint64_t *new_out) {
    AVFilterInOut *in=VF_PTR(AVFilterInOut,input),*out=VF_PTR(AVFilterInOut,output);
    *rc=(uint64_t)(int64_t)avfilter_graph_parse_ptr(VF_PTR(AVFilterGraph,g),VF_PTR(const char,text),&in,&out,NULL);
    *new_in=(uintptr_t)in;*new_out=(uintptr_t)out;return true;
}
bool ffplay_graph_link(uint64_t src,uint64_t sink,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)avfilter_link(VF_PTR(AVFilterContext,src),0,VF_PTR(AVFilterContext,sink),0);return true;
}
bool ffplay_graph_swap(uint64_t g,uint64_t a,uint64_t b) {
    AVFilterContext **filters=VF_PTR(AVFilterGraph,g)->filters;
    FFSWAP(AVFilterContext *,filters[a],filters[b]);return true;
}
bool ffplay_graph_commit(uint64_t g,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)avfilter_graph_config(VF_PTR(AVFilterGraph,g),NULL);return true;
}
bool ffplay_graph_endpoint_free(uint64_t e) {
    AVFilterInOut *v=VF_PTR(AVFilterInOut,e);avfilter_inout_free(&v);return true;
}
bool ffplay_filter_parameters_new(uint64_t *handle) { *handle=(uintptr_t)av_buffersrc_parameters_alloc();return true; }
bool ffplay_filter_parameters_free(uint64_t h) { av_free(VF_PTR(void,h));return true; }
bool ffplay_filter_format_counts(uint64_t *render,uint64_t *map) {
    *render=renderer_info.num_texture_formats;*map=FF_ARRAY_ELEMS(sdl_texture_format_map);return true;
}
bool ffplay_filter_renderer_format(uint64_t i,uint64_t *fmt) { *fmt=renderer_info.texture_formats[i];return true; }
bool ffplay_filter_map_format(uint64_t i,uint64_t *texture,uint64_t *codec) {
    *texture=sdl_texture_format_map[i].texture_fmt;*codec=sdl_texture_format_map[i].format;return true;
}
bool ffplay_filter_add_format(uint64_t h,uint64_t i,uint64_t fmt) {
    VF_JOB(h)->formats[i]=(enum AVPixelFormat)fmt;return true;
}
bool ffplay_filter_scale_option(uint64_t previous,uint64_t *entry) {
    *entry=(uintptr_t)av_dict_iterate(sws_dict,VF_PTR(const AVDictionaryEntry,previous));return true;
}
bool ffplay_filter_match_key(uint64_t entry,const uint8_t *bytes,size_t size,uint64_t *yes) {
    const char *key=VF_PTR(const AVDictionaryEntry,entry)->key;
    *yes=strlen(key)==size && !memcmp(key,bytes,size);return true;
}
bool ffplay_filter_append_option(uint64_t h,uint64_t entry) {
    FFPlayVideoFilter *v=VF_JOB(h);const AVDictionaryEntry *e=VF_PTR(const AVDictionaryEntry,entry);
    av_strlcatf(v->scale_options,sizeof(v->scale_options),"%s=%s:",e->key,e->value);return true;
}
bool ffplay_filter_append_named(uint64_t h,uint64_t entry,const uint8_t *bytes,size_t size) {
    FFPlayVideoFilter *v=VF_JOB(h);const AVDictionaryEntry *e=VF_PTR(const AVDictionaryEntry,entry);
    av_strlcatf(v->scale_options,sizeof(v->scale_options),"%.*s=%s:",(int)size,(const char *)bytes,e->value);return true;
}
bool ffplay_filter_options_length(uint64_t h,uint64_t *out) { *out=strlen(VF_JOB(h)->scale_options);return true; }
bool ffplay_filter_terminate_options(uint64_t h,uint64_t index) { VF_JOB(h)->scale_options[index]=0;return true; }
bool ffplay_filter_store_options(uint64_t h) {
    FFPlayVideoFilter *v=VF_JOB(h);v->graph->scale_sws_opts=av_strdup(v->scale_options);return true;
}
bool ffplay_filter_alloc(uint64_t h,uint64_t sink,uint64_t *f) {
    static const char *const types[]={"buffer","buffersink"},*const names[]={"ffplay_buffer","ffplay_buffersink"};
    *f=(uintptr_t)avfilter_graph_alloc_filter(VF_JOB(h)->graph,avfilter_get_by_name(types[sink]),names[sink]);
    return true;
}
bool ffplay_filter_input_parameters(uint64_t h,uint64_t par,uint64_t filter,uint64_t *rc) {
    FFPlayVideoFilter *j=VF_JOB(h);const AVFrame *f=j->frame;AVBufferSrcParameters *p=VF_PTR(AVBufferSrcParameters,par);
    p->format=f->format;p->time_base=j->state->video_st->time_base;p->width=f->width;p->height=f->height;
    p->sample_aspect_ratio=j->codec->sample_aspect_ratio;p->color_space=f->colorspace;p->color_range=f->color_range;
    p->alpha_mode=f->alpha_mode;p->frame_rate=j->rate;p->hw_frames_ctx=f->hw_frames_ctx;
    *rc=(uint64_t)(int64_t)av_buffersrc_parameters_set(VF_PTR(AVFilterContext,filter),p);return true;
}
bool ffplay_filter_init(uint64_t filter,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)avfilter_init_dict(VF_PTR(AVFilterContext,filter),NULL);return true;
}
bool ffplay_filter_formats(uint64_t h,uint64_t filter,uint64_t count,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)av_opt_set_array(VF_PTR(AVFilterContext,filter),"pixel_formats",AV_OPT_SEARCH_CHILDREN,
                                           0,(unsigned)count,AV_OPT_TYPE_PIXEL_FMT,VF_JOB(h)->formats);return true;
}
bool ffplay_filter_vulkan(uint64_t *yes) { *yes=vk_renderer!=NULL;return true; }
bool ffplay_filter_colors(uint64_t filter,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)av_opt_set_array(VF_PTR(AVFilterContext,filter),"colorspaces",AV_OPT_SEARCH_CHILDREN,
             0,FF_ARRAY_ELEMS(sdl_supported_color_spaces),AV_OPT_TYPE_INT,sdl_supported_color_spaces);return true;
}
bool ffplay_filter_alpha(uint64_t filter,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)av_opt_set_array(VF_PTR(AVFilterContext,filter),"alphamodes",AV_OPT_SEARCH_CHILDREN,
             0,FF_ARRAY_ELEMS(sdl_supported_alpha_modes),AV_OPT_TYPE_INT,sdl_supported_alpha_modes);return true;
}
bool ffplay_filter_auto(uint64_t *yes) { *yes=autorotate;return true; }
bool ffplay_filter_frame_matrix(uint64_t h,uint64_t *matrix) {
    AVFrameSideData *s=av_frame_get_side_data(VF_JOB(h)->frame,AV_FRAME_DATA_DISPLAYMATRIX);
    *matrix=s?(uintptr_t)s->data:0;return true;
}
bool ffplay_filter_stream_matrix(uint64_t h,uint64_t *matrix) {
    const AVCodecParameters *c=VF_JOB(h)->state->video_st->codecpar;
    const AVPacketSideData *s=av_packet_side_data_get(c->coded_side_data,c->nb_coded_side_data,AV_PKT_DATA_DISPLAYMATRIX);
    *matrix=s?(uintptr_t)s->data:0;return true;
}
bool ffplay_filter_matrix_value(uint64_t matrix,uint64_t index,uint64_t *v) {
    *v=(uint64_t)(int64_t)VF_PTR(const int32_t,matrix)[index];return true;
}
bool ffplay_filter_rotation(uint64_t matrix,uint64_t *angle) {
    *angle=av_double2int(get_rotation(VF_PTR(int32_t,matrix)));return true;
}
bool ffplay_filter_create_transform(uint64_t h,uint64_t kind,uint64_t arg,uint64_t theta,uint64_t *rc,uint64_t *out) {
    static const char *const types[]={"transpose","hflip","vflip","rotate"};
    static const char *const names[]={"ffplay_transpose","ffplay_hflip","ffplay_vflip","ffplay_rotate"};
    static const char *const transpose[]={"clock","cclock_flip","cclock","clock_flip"};
    const char *option=NULL;char degrees[64];AVFilterContext *filter=NULL;
    if (kind==0) option=transpose[arg];
    if (kind==3) { snprintf(degrees,sizeof(degrees),"%f*PI/180",av_int2double(theta));option=degrees; }
    *rc=(uint64_t)(int64_t)avfilter_graph_create_filter(&filter,avfilter_get_by_name(types[kind]),names[kind],
                                                      option,NULL,VF_JOB(h)->graph);
    *out=(uintptr_t)filter;return true;
}
bool ffplay_filter_publish(uint64_t h,uint64_t source,uint64_t sink) {
    VideoState *s=VF_JOB(h)->state;s->in_video_filter=VF_PTR(AVFilterContext,source);s->out_video_filter=VF_PTR(AVFilterContext,sink);return true;
}
#undef VF_JOB
#undef VF_PTR
#endif
