#undef stream_component_open
#undef stream_component_close
#undef do_exit
#include <fenv.h>

static int send_event(VideoState *state, SDL_Event ev)
{
    if (SDL_PushEvent(&ev) != 1) return 0;
    ev.type = SDL_QUIT;
    if (SDL_PushEvent(&ev) != 1) return 0;
    if (!setjmp(channel_quit)) event_loop(state);
    return 1;
}

static int press_key(VideoState *state, SDL_Keycode key)
{
    SDL_Event ev = {.type = SDL_KEYDOWN};
    ev.key.keysym.sym = key;
    return send_event(state,ev);
}

#include "seek_cases.h"

static int check_programs(void) {
    AVFormatContext *ic=avformat_alloc_context();
    if (!ic || SDL_Init(SDL_INIT_EVENTS)) return 2;
    const enum AVMediaType types[]={AVMEDIA_TYPE_VIDEO,AVMEDIA_TYPE_AUDIO,AVMEDIA_TYPE_AUDIO,AVMEDIA_TYPE_VIDEO,
                                    AVMEDIA_TYPE_AUDIO,AVMEDIA_TYPE_SUBTITLE,AVMEDIA_TYPE_SUBTITLE,AVMEDIA_TYPE_VIDEO};
    for (int i=0;i<FF_ARRAY_ELEMS(types);++i) {
        AVStream *st=avformat_new_stream(ic,NULL);
        if (!st) return 2;
        st->codecpar->codec_type=types[i];
        st->codecpar->sample_rate=i==1?0:48000;
        st->codecpar->ch_layout.nb_channels=i==2?0:2;
    }
    if (!av_new_program(ic,10) || !av_new_program(ic,20)) return 2;
    const int first[]={4,0,5,2},second[]={3,1,6};
    for (unsigned i=0;i<FF_ARRAY_ELEMS(first);++i) av_program_add_stream_index(ic,10,first[i]);
    for (unsigned i=0;i<FF_ARRAY_ELEMS(second);++i) av_program_add_stream_index(ic,20,second[i]);
    const int videos[]={-1,0,3,7}; const int keys[]={SDLK_a,SDLK_t,SDLK_v};
    for (unsigned v=0;v<FF_ARRAY_ELEMS(videos);++v)
        for (int last=-1;last<(int)ic->nb_streams;++last)
            for (unsigned k=0;k<FF_ARRAY_ELEMS(keys);++k) {
                static VideoState is; is=(VideoState){0}; is.ic=ic; is.width=32;
                is.video_stream=videos[v]; is.audio_stream=4; is.subtitle_stream=5;
                is.last_audio_stream=is.last_video_stream=is.last_subtitle_stream=last;
                channel_closed=channel_opened=-99;
                if (!press_key(&is,keys[k])) return 2;
                printf("%d %d %d %d %d %d\n",videos[v],last,keys[k],channel_closed,channel_opened,is.last_subtitle_stream);
            }
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    const SDL_Keycode volume_keys[]={SDLK_9,SDLK_0};
    for (unsigned m=0;m<FF_ARRAY_ELEMS(modes);++m) {
        if (fesetround(modes[m])) return 2;
        for (int v=0;v<=SDL_MIX_MAXVOLUME;++v)
            for (unsigned k=0;k<FF_ARRAY_ELEMS(volume_keys);++k) {
                static VideoState state;
                state.width=32;
                state.audio_volume=v;
                if (!press_key(&state,volume_keys[k])) return 2;
                printf("volume %u %d %u %d\n",m,v,k,state.audio_volume);
            }
    }
    fesetround(FE_TONEAREST);
    avformat_free_context(ic);
    if (!check_seeks()) return 2;
    SDL_Quit();
    return 0;
}
