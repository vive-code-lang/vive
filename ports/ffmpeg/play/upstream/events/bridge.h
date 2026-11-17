/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_EVENTS_BRIDGE_H
#define VIVE_FFPLAY_EVENTS_BRIDGE_H
#include "libavutil/intfloat.h"
#include <ffplay_events_abi.h>
#include <ffplay_events_seek.h>

static VideoState *event_state(uint64_t s) { return (VideoState *)(uintptr_t)s; }

bool ffplay_ev_streams(uint64_t s,uint64_t *v,uint64_t *a,uint64_t *sub,uint64_t *lv,
                       uint64_t *la,uint64_t *ls,uint64_t *count)
{
    VideoState *is=event_state(s);
    *v=is->video_stream; *a=is->audio_stream; *sub=is->subtitle_stream;
    *lv=is->last_video_stream; *la=is->last_audio_stream; *ls=is->last_subtitle_stream;
    *count=is->ic->nb_streams; return true;
}

bool ffplay_ev_find_program(uint64_t s,uint64_t video,uint64_t *program) {
    *program=(uintptr_t)av_find_program_from_stream(event_state(s)->ic,NULL,(int)video); return true;
}
bool ffplay_ev_program_size(uint64_t program,uint64_t *n) {
    *n=((AVProgram *)(uintptr_t)program)->nb_stream_indexes; return true;
}
bool ffplay_ev_program_stream(uint64_t program,uint64_t slot,uint64_t *index) {
    *index=((AVProgram *)(uintptr_t)program)->stream_index[slot]; return true;
}
bool ffplay_ev_stream_properties(uint64_t s,uint64_t index,uint64_t *kind,uint64_t *rate,uint64_t *channels) {
    const AVCodecParameters *par=event_state(s)->ic->streams[index]->codecpar;
    *kind=par->codec_type; *rate=par->sample_rate; *channels=par->ch_layout.nb_channels; return true;
}
bool ffplay_ev_clear_subtitle(uint64_t s) { event_state(s)->last_subtitle_stream=-1; return true; }
bool ffplay_ev_switch_log(uint64_t kind,uint64_t old,uint64_t index) {
    av_log(NULL,AV_LOG_INFO,"Switch %s stream from #%d to #%d\n",av_get_media_type_string(kind),(int)old,(int)index);
    return true;
}
bool ffplay_ev_close_stream(uint64_t s,uint64_t index) { stream_component_close(event_state(s),(int)index); return true; }
bool ffplay_ev_open_stream(uint64_t s,uint64_t index) { stream_component_open(event_state(s),(int)index); return true; }

bool ffplay_ev_is_paused(uint64_t s,uint64_t *flag) { *flag=event_state(s)->paused; return true; }
bool ffplay_ev_pause_info(uint64_t s,uint64_t *paused,uint64_t *timer,uint64_t *last,uint64_t *read_ret,uint64_t *enosys) {
    VideoState *is=event_state(s);
    *paused=is->paused; *timer=av_double2int(is->frame_timer); *last=av_double2int(is->vidclk.last_updated);
    *read_ret=is->read_pause_return; *enosys=AVERROR(ENOSYS); return true;
}
bool ffplay_ev_timer_set(uint64_t s,uint64_t value) { event_state(s)->frame_timer=av_int2double(value); return true; }
bool ffplay_ev_clock_resume(uint64_t s) { event_state(s)->vidclk.paused=0; return true; }
bool ffplay_ev_clock_rebase(uint64_t s,uint64_t video) {
    VideoState *is=event_state(s);
    Clock *clock=video?&is->vidclk:&is->extclk;
    set_clock(clock,get_clock(clock),clock->serial); return true;
}
bool ffplay_ev_pause_set(uint64_t s,uint64_t value) {
    VideoState *is=event_state(s);
    is->paused=is->audclk.paused=is->vidclk.paused=is->extclk.paused=(int)value;
    return true;
}
bool ffplay_ev_step_set(uint64_t s,uint64_t step) { event_state(s)->step=(int)step; return true; }
bool ffplay_ev_sound(uint64_t s,uint64_t *volume,uint64_t *muted) {
    *volume=event_state(s)->audio_volume; *muted=event_state(s)->muted; return true;
}
bool ffplay_ev_mute(uint64_t s,uint64_t value) { event_state(s)->muted=(int)value; return true; }
bool ffplay_ev_volume_set(uint64_t s,uint64_t value) { event_state(s)->audio_volume=(int)value; return true; }
bool ffplay_ev_fullscreen(uint64_t *value) { *value=is_full_screen; return true; }
bool ffplay_ev_set_fullscreen(uint64_t value) {
    is_full_screen=(int)value;
    SDL_SetWindowFullscreen(window,value?SDL_WINDOW_FULLSCREEN_DESKTOP:0); return true;
}
bool ffplay_ev_display(uint64_t s,uint64_t *mode,uint64_t *video,uint64_t *audio) {
    VideoState *is=event_state(s); *mode=is->show_mode;
    *video=(uintptr_t)is->video_st; *audio=(uintptr_t)is->audio_st; return true;
}
bool ffplay_ev_set_display(uint64_t s,uint64_t mode) { event_state(s)->show_mode=(int)mode; return true; }
bool ffplay_ev_force_refresh(uint64_t s) { event_state(s)->force_refresh=1; return true; }
bool ffplay_ev_parse_dimension(uint64_t option,uint64_t argument,uint64_t *status,uint64_t *bits) {
    double n=0.0;
    *status=parse_number((const char *)(uintptr_t)option,(const char *)(uintptr_t)argument,OPT_TYPE_INT64,1,INT_MAX,&n);
    *bits=av_double2int(n); return true;
}
bool ffplay_ev_set_dimension(uint64_t axis,uint64_t value) {
    if (axis) screen_height=(int)value; else screen_width=(int)value; return true;
}

bool ffplay_ev_pump(void) { SDL_PumpEvents(); return true; }
bool ffplay_ev_peep(uint64_t e,uint64_t *ready) {
    *ready=SDL_PeepEvents((SDL_Event *)(uintptr_t)e,1,SDL_GETEVENT,SDL_FIRSTEVENT,SDL_LASTEVENT)!=0; return true;
}
bool ffplay_ev_fields(uint64_t e,uint64_t *kind,uint64_t *code,uint64_t *x,uint64_t *y) {
    const SDL_Event *event=(const SDL_Event *)(uintptr_t)e;
    *kind=event->type; *code=*x=*y=0;
    switch(event->type) {
    case SDL_KEYDOWN: *code=event->key.keysym.sym; break;
    case SDL_MOUSEMOTION: *code=event->motion.state; *x=event->motion.x; break;
    case SDL_MOUSEBUTTONDOWN: *code=event->button.button; *x=event->button.x; break;
    case SDL_WINDOWEVENT: *code=event->window.event; *x=event->window.data1; *y=event->window.data2; break;
    }
    return true;
}
bool ffplay_ev_time_now(uint64_t *stamp) { *stamp=av_gettime_relative(); return true; }
bool ffplay_ev_cursor(uint64_t *hidden,uint64_t *stamp) { *hidden=cursor_hidden; *stamp=cursor_last_shown; return true; }
bool ffplay_ev_show_cursor(uint64_t visible) { SDL_ShowCursor((int)visible); cursor_hidden=!visible; return true; }
bool ffplay_ev_cursor_time(uint64_t stamp) { cursor_last_shown=(int64_t)stamp; return true; }
bool ffplay_ev_sleep(uint64_t usecs) { av_usleep((int64_t)usecs); return true; }
bool ffplay_ev_refresh_state(uint64_t s,uint64_t *mode,uint64_t *paused,uint64_t *force) {
    VideoState *is=event_state(s);
    *mode=is->show_mode; *paused=is->paused; *force=is->force_refresh; return true;
}
bool ffplay_ev_present(uint64_t s,uint64_t remaining,uint64_t *next) {
    double seconds=av_int2double(remaining); video_refresh(event_state(s),&seconds); *next=av_double2int(seconds); return true;
}
bool ffplay_ev_interface(uint64_t s,uint64_t *width,uint64_t *key_exit,uint64_t *mouse_exit) {
    *width=event_state(s)->width; *key_exit=exit_on_keydown; *mouse_exit=exit_on_mousedown; return true;
}
bool ffplay_ev_filters(uint64_t s,uint64_t *mode,uint64_t *index,uint64_t *count) {
    *mode=event_state(s)->show_mode; *index=event_state(s)->vfilter_idx; *count=nb_vfilters; return true;
}
bool ffplay_ev_set_filter(uint64_t s,uint64_t index) { event_state(s)->vfilter_idx=(int)index; return true; }
bool ffplay_ev_resize(uint64_t s,uint64_t width,uint64_t height,uint64_t *texture,uint64_t *renderer_out) {
    VideoState *is=event_state(s);
    screen_width=is->width=(int)width; screen_height=is->height=(int)height;
    *texture=(uintptr_t)is->vis_texture; *renderer_out=(uintptr_t)vk_renderer; return true;
}
bool ffplay_ev_release_texture(uint64_t s) {
    VideoState *is=event_state(s); SDL_DestroyTexture(is->vis_texture); is->vis_texture=NULL; return true;
}
bool ffplay_ev_resize_vulkan(uint64_t width,uint64_t height) {
    vk_renderer_resize(vk_renderer,(int)width,(int)height); return true;
}
#endif
