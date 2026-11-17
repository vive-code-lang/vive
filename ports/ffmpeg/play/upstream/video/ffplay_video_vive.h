/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c, Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_VIDEO_BRIDGE_H
#define VIVE_FFPLAY_VIDEO_BRIDGE_H
#include "vive_ffplay_video.h"
#include "ffplay_video_abi.h"
#include "ffplay/filter_pump.h"
#include "libavutil/intfloat.h"

static int queue_picture(VideoState *,AVFrame *,double,double,int64_t,int);
static int get_video_frame(VideoState *,AVFrame *);
static int configure_video_filters(AVFilterGraph *,VideoState *,const char *,AVFrame *);
#define FV_PTR(type,h) ((type *)(uintptr_t)(h))
#define FV_STATE(h) FV_PTR(VideoState,h)
#define FV_FRAME(h) FV_PTR(AVFrame,h)
#define FV_SLOT(h) FV_PTR(Frame,h)

bool ffplay_video_debug(uint64_t frame,uint64_t pts) {
#ifdef DEBUG_SYNC
    printf("frame_type=%c pts=%0.3f\n",av_get_picture_type_char(FV_FRAME(frame)->pict_type),av_int2double(pts));
#endif
    return true;
}
bool ffplay_video_picture_slot(uint64_t h,uint64_t *slot) {
    *slot=(uintptr_t)frame_queue_peek_writable(&FV_STATE(h)->pictq);return true;
}
bool ffplay_video_picture_fields(uint64_t slot,uint64_t frame,uint64_t pts,uint64_t duration,uint64_t pos,uint64_t serial) {
    Frame *p=FV_SLOT(slot);AVFrame *f=FV_FRAME(frame);
    p->sar=f->sample_aspect_ratio;p->uploaded=0;p->width=f->width;p->height=f->height;p->format=f->format;
    p->pts=av_int2double(pts);p->duration=av_int2double(duration);p->pos=(int64_t)pos;p->serial=(int)serial;return true;
}
bool ffplay_video_window_size(uint64_t slot) {
    Frame *p=FV_SLOT(slot);set_default_window_size(p->width,p->height,p->sar);return true;
}
bool ffplay_video_move(uint64_t slot,uint64_t frame) {
    av_frame_move_ref(FV_SLOT(slot)->frame,FV_FRAME(frame));return true;
}
bool ffplay_video_picture_push(uint64_t state) { frame_queue_push(&FV_STATE(state)->pictq);return true; }
bool ffplay_video_receive(uint64_t state,uint64_t frame,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)decoder_decode_frame(&FV_STATE(state)->viddec,FV_FRAME(frame),NULL);return true;
}
bool ffplay_video_picture_clock(uint64_t state,uint64_t frame,uint64_t *pts,uint64_t *num,uint64_t *den) {
    const AVRational tb=FV_STATE(state)->video_st->time_base;*pts=FV_FRAME(frame)->pts;*num=tb.num;*den=tb.den;return true;
}
bool ffplay_video_guess_aspect(uint64_t state,uint64_t frame) {
    VideoState *s=FV_STATE(state);AVFrame *f=FV_FRAME(frame);
    f->sample_aspect_ratio=av_guess_sample_aspect_ratio(s->ic,s->video_st,f);return true;
}
bool ffplay_video_drop_policy(uint64_t *v) { *v=(uint64_t)(int64_t)framedrop;return true; }
bool ffplay_video_master(uint64_t h,uint64_t *yes) { *yes=get_master_sync_type(FV_STATE(h))==AV_SYNC_VIDEO_MASTER;return true; }
bool ffplay_video_master_clock(uint64_t h,uint64_t *bits) { *bits=av_double2int(get_master_clock(FV_STATE(h)));return true; }
bool ffplay_video_filter_delay(uint64_t h,uint64_t *bits) { *bits=av_double2int(FV_STATE(h)->frame_last_filter_delay);return true; }
bool ffplay_video_clock_serials(uint64_t h,uint64_t *serial,uint64_t *clock) {
    *serial=FV_STATE(h)->viddec.pkt_serial;*clock=FV_STATE(h)->vidclk.serial;return true;
}
bool ffplay_video_packets(uint64_t h,uint64_t *n) { *n=FV_STATE(h)->videoq.nb_packets;return true; }
bool ffplay_video_drops(uint64_t h,uint64_t *n) { *n=FV_STATE(h)->frame_drops_early;return true; }
bool ffplay_video_set_drops(uint64_t h,uint64_t n) { FV_STATE(h)->frame_drops_early=(int)n;return true; }
bool ffplay_video_unref(uint64_t h) { av_frame_unref(FV_FRAME(h));return true; }
bool ffplay_video_alloc_frame(uint64_t *h) { *h=(uintptr_t)av_frame_alloc();return true; }
bool ffplay_video_free_frame(uint64_t h) { AVFrame *f=FV_FRAME(h);av_frame_free(&f);return true; }
bool ffplay_video_initial_rate(uint64_t h,uint64_t *n,uint64_t *d) {
    VideoState *s=FV_STATE(h);AVRational r=av_guess_frame_rate(s->ic,s->video_st,NULL);*n=r.num;*d=r.den;return true;
}
bool ffplay_video_get(uint64_t h,uint64_t frame,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)get_video_frame(FV_STATE(h),FV_FRAME(frame));return true;
}
bool ffplay_video_specification(uint64_t h,uint64_t frame,uint64_t *w,uint64_t *height,uint64_t *fmt,uint64_t *serial,uint64_t *index) {
    AVFrame *f=FV_FRAME(frame);VideoState *s=FV_STATE(h);
    *w=f->width;*height=f->height;*fmt=f->format;*serial=s->viddec.pkt_serial;*index=s->vfilter_idx;return true;
}
bool ffplay_video_changed(uint64_t h,uint64_t frame,uint64_t w,uint64_t height,uint64_t fmt,uint64_t serial) {
    AVFrame *f=FV_FRAME(frame);
    av_log(NULL,AV_LOG_DEBUG,"Video frame changed from size:%dx%d format:%s serial:%d to size:%dx%d format:%s serial:%d\n",
           (int)w,(int)height,(const char *)av_x_if_null(av_get_pix_fmt_name((enum AVPixelFormat)fmt),"none"),(int)serial,
           f->width,f->height,(const char *)av_x_if_null(av_get_pix_fmt_name(f->format),"none"),FV_STATE(h)->viddec.pkt_serial);
    return true;
}
bool ffplay_video_free_graph(uint64_t h) { AVFilterGraph *g=FV_PTR(AVFilterGraph,h);avfilter_graph_free(&g);return true; }
bool ffplay_video_alloc_graph(uint64_t *h) { *h=(uintptr_t)avfilter_graph_alloc();return true; }
bool ffplay_video_threads(uint64_t h) { FV_PTR(AVFilterGraph,h)->nb_threads=filter_nbthreads;return true; }
bool ffplay_video_configure(uint64_t h,uint64_t frame,uint64_t graph,uint64_t *rc) {
    VideoState *s=FV_STATE(h);
    *rc=(uint64_t)(int64_t)configure_video_filters(FV_PTR(AVFilterGraph,graph),s,
                            vfilters_list?vfilters_list[s->vfilter_idx]:NULL,FV_FRAME(frame));return true;
}
bool ffplay_video_stop_event(uint64_t h) {
    SDL_Event event;event.type=FF_QUIT_EVENT;event.user.data1=FV_STATE(h);SDL_PushEvent(&event);return true;
}
bool ffplay_video_filters(uint64_t h,uint64_t *source,uint64_t *sink) {
    *source=(uintptr_t)FV_STATE(h)->in_video_filter;*sink=(uintptr_t)FV_STATE(h)->out_video_filter;return true;
}
bool ffplay_video_sink_rate(uint64_t h,uint64_t *n,uint64_t *d) {
    AVRational r=av_buffersink_get_frame_rate(FV_PTR(AVFilterContext,h));*n=r.num;*d=r.den;return true;
}
static FFplayFilterPump ffplay_v_pump(uint64_t h,uint64_t frame,uint64_t source,uint64_t sink,int *status) {
    VideoState *s=FV_STATE(h);
    return (FFplayFilterPump){s,&s->viddec,FV_PTR(AVFilterContext,source),FV_PTR(AVFilterContext,sink),FV_FRAME(frame),status};
}
bool ffplay_video_submit(uint64_t h,uint64_t frame,uint64_t source,uint64_t sink,uint64_t *code) {
    int status=0;FFplayFilterPump p=ffplay_v_pump(h,frame,source,sink,&status);
    vive_play_pump_submit((uintptr_t)&p);*code=(uint64_t)(int64_t)status;return true;
}
bool ffplay_video_pull(uint64_t h,uint64_t frame,uint64_t source,uint64_t sink,uint64_t previous,uint64_t end,uint64_t *ready,uint64_t *code) {
    int status=(int)previous;FFplayFilterPump p=ffplay_v_pump(h,frame,source,sink,&status);
    *ready=vive_play_pump_pull((uintptr_t)&p,1,previous,end);*code=(uint64_t)(int64_t)status;return true;
}
bool ffplay_video_observe_delay(uint64_t h,uint64_t frame,uint64_t source,uint64_t sink) {
    int status=0;FFplayFilterPump p=ffplay_v_pump(h,frame,source,sink,&status);return vive_play_pump_delay((uintptr_t)&p);
}
bool ffplay_video_frame_position(uint64_t frame,uint64_t *pos) {
    AVBufferRef *ref=FV_FRAME(frame)->opaque_ref;*pos=ref?(uint64_t)((FrameData *)ref->data)->pkt_pos:UINT64_MAX;return true;
}
bool ffplay_video_filtered_clock(uint64_t frame,uint64_t sink,uint64_t *pts,uint64_t *n,uint64_t *d) {
    AVRational tb=av_buffersink_get_time_base(FV_PTR(AVFilterContext,sink));*pts=FV_FRAME(frame)->pts;*n=tb.num;*d=tb.den;return true;
}
bool ffplay_video_serial(uint64_t h,uint64_t *s) { *s=FV_STATE(h)->viddec.pkt_serial;return true; }
bool ffplay_video_queue(uint64_t h,uint64_t frame,uint64_t pts,uint64_t duration,uint64_t pos,uint64_t seq,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)queue_picture(FV_STATE(h),FV_FRAME(frame),av_int2double(pts),av_int2double(duration),(int64_t)pos,(int)seq);return true;
}
bool ffplay_video_generations(uint64_t h,uint64_t *queue,uint64_t *decoder) {
    *queue=FV_STATE(h)->videoq.serial;*decoder=FV_STATE(h)->viddec.pkt_serial;return true;
}
bool ffplay_video_subtitle_slot(uint64_t h,uint64_t *slot) { *slot=(uintptr_t)frame_queue_peek_writable(&FV_STATE(h)->subpq);return true; }
bool ffplay_video_decode_subtitle(uint64_t h,uint64_t slot,uint64_t *rc) {
    *rc=(uint64_t)(int64_t)decoder_decode_frame(&FV_STATE(h)->subdec,NULL,&FV_SLOT(slot)->sub);return true;
}
bool ffplay_video_subtitle_format(uint64_t slot,uint64_t *fmt) { *fmt=FV_SLOT(slot)->sub.format;return true; }
bool ffplay_video_subtitle_stamp(uint64_t slot,uint64_t *pts) { *pts=FV_SLOT(slot)->sub.pts;return true; }
bool ffplay_video_subtitle_fields(uint64_t h,uint64_t slot,uint64_t pts) {
    Frame *s=FV_SLOT(slot);Decoder *d=&FV_STATE(h)->subdec;
    s->pts=av_int2double(pts);s->serial=d->pkt_serial;s->width=d->avctx->width;s->height=d->avctx->height;
    s->uploaded=0;return true;
}
bool ffplay_video_subtitle_push(uint64_t h) { frame_queue_push(&FV_STATE(h)->subpq);return true; }
bool ffplay_video_subtitle_free(uint64_t slot) { avsubtitle_free(&FV_SLOT(slot)->sub);return true; }
#undef FV_PTR
#undef FV_STATE
#undef FV_FRAME
#undef FV_SLOT
#endif
