#define _POSIX_C_SOURCE 200809L
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include "source.h"
#include "range.h"
#include "pull.h"
#ifdef VIVE_PLAY_VIDEO
#include "video.h"
#endif
#include <errno.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

struct Options {
    const char *name, *format;
    uint64_t start, duration;
    int volume;
    bool autoexit, nodisp, stats, an, vn;
};

struct Audio {
    SDL_AudioDeviceID device;
    uint8_t *ring;
    uint64_t capacity, head, used, frame, period, rate, align, clock_at;
    int64_t clock;
    uint64_t waited;
    unsigned volume;
    bool started, eof, drained, paused, failed;
};

static volatile sig_atomic_t interrupted;
static void interrupt(int sig) { (void)sig; interrupted=1; }

static void mix(struct Audio *p, uint8_t *dst, const uint8_t *src, size_t n) {
    if (p->volume == SDL_MIX_MAXVOLUME) memcpy(dst,src,n);
    else if (p->volume) SDL_MixAudioFormat(dst,src,AUDIO_S16SYS,(Uint32)n,(int)p->volume);
}

/* Only SDL and the checked whole-frame plan touch the device callback. */
static void audio_callback(void *opaque, Uint8 *dst, int len) {
    struct Audio *p=opaque;
    memset(dst,0,(size_t)len);
    uint64_t count, next, clock;
    if (!vive_play_audio_tick(p->frame,p->used,(unsigned)len/p->align,p->period,p->rate,&count,&next,&clock)) {
        p->failed=true; return;
    }
    if (count) {
        uint64_t first=count < p->capacity-p->head ? count : p->capacity-p->head;
        mix(p,dst,p->ring+p->head*p->align,(size_t)(first*p->align));
        if (first<count) mix(p,dst+first*p->align,p->ring,(size_t)((count-first)*p->align));
        p->head=(p->head+count)%p->capacity;
        p->used-=count; p->frame=next; p->clock=(int64_t)clock;
        p->clock_at=SDL_GetPerformanceCounter();
    }
    uint64_t waited, done;
    if (!vive_play_audio_drain(p->eof,count,p->waited,&waited,&done)) { p->failed=true; return; }
    p->waited=waited; p->drained=done;
}

static void set_origin(struct Audio *p, uint64_t target) {
    uint64_t taken, next, clock;
    SDL_LockAudioDevice(p->device);
    p->head=0; p->used=0; p->frame=target; p->eof=false; p->waited=0; p->drained=false;
    if (!vive_play_audio_tick(target,0,0,p->period,p->rate,&taken,&next,&clock)) p->failed=true;
    p->clock=(int64_t)clock; p->clock_at=SDL_GetPerformanceCounter();
    SDL_UnlockAudioDevice(p->device);
}

static bool open_audio(struct Audio *p, struct PlaySource *s, uint64_t period, unsigned volume) {
    SDL_AudioSpec wanted={0}, got={0};
    p->period=period; p->rate=s->rate; p->align=2*s->channels;
    p->capacity=period*8; p->volume=volume;
    p->ring=malloc((size_t)(p->capacity*p->align));
    if (!p->ring) return false;
    wanted.freq=(int)s->rate; wanted.channels=(Uint8)s->channels; wanted.format=AUDIO_S16SYS;
    wanted.samples=(Uint16)period; wanted.callback=audio_callback; wanted.userdata=p;
    p->device=SDL_OpenAudioDevice(NULL,0,&wanted,&got,0);
    if (!p->device || got.format!=AUDIO_S16SYS || got.channels!=s->channels || got.freq!=(int)s->rate)
        return false;
    p->period=got.samples;
    set_origin(p,s->frame);
    return true;
}

static size_t append(struct Audio *p, const uint8_t *src, size_t frames) {
    SDL_LockAudioDevice(p->device);
    size_t room=(size_t)(p->capacity-p->used);
    if (frames>room) frames=room;
    uint64_t at=(p->head+p->used)%p->capacity;
    size_t first=frames<p->capacity-at?frames:(size_t)(p->capacity-at);
    memcpy(p->ring+at*p->align,src,first*p->align);
    if (frames>first) memcpy(p->ring,src+first*p->align,(frames-first)*p->align);
    p->used+=frames;
    SDL_UnlockAudioDevice(p->device);
    if (!p->started && frames) { p->started=true; SDL_PauseAudioDevice(p->device,0); }
    return frames;
}

static int64_t audio_clock(struct Audio *p) {
    SDL_LockAudioDevice(p->device);
    int64_t time=p->clock;
    if (p->started && !p->paused)
        time+=(int64_t)((SDL_GetPerformanceCounter()-p->clock_at)*1000000.0 / SDL_GetPerformanceFrequency());
    SDL_UnlockAudioDevice(p->device);
    return time;
}

static bool pump(struct Audio *p, struct PlaySource *s, uint64_t packet, bool *seeked) {
    SDL_Event e;
    *seeked=false;
    while (SDL_PollEvent(&e)) {
        if (e.type==SDL_QUIT) { interrupted=1; return true; }
        if (e.type!=SDL_KEYDOWN) continue;
        SDL_Keycode key=e.key.keysym.sym;
        if (key==SDLK_q || key==SDLK_ESCAPE) { interrupted=1; return true; }
        if (key==SDLK_p || key==SDLK_SPACE) {
            int64_t now=audio_clock(p);
            SDL_PauseAudioDevice(p->device,1);
            p->paused=!p->paused; p->clock=now; p->clock_at=SDL_GetPerformanceCounter();
            if (!p->paused && p->started) SDL_PauseAudioDevice(p->device,0);
        }
        if ((key==SDLK_LEFT || key==SDLK_RIGHT) && s->seekable && !s->compressed) {
            int64_t micros=audio_clock(p)+(key==SDLK_RIGHT?INT64_C(10000000):-INT64_C(10000000));
            uint64_t target;
            if (!vive_play_seek_frame(micros>0?(uint64_t)micros:0,s->rate,&target)) return false;
            if (!play_source_seek(s,target,packet)) continue;
            set_origin(p,s->frame); *seeked=true;
        }
    }
    return true;
}

struct AudioRead { struct PlaySource *source;uint64_t packet; };
static bool read_audio(void *opaque,struct PlayPacket *out) {
    struct AudioRead *r=opaque;
    return play_source_packet(r->source,r->packet,&out->data,&out->bytes,&out->pts);
}

static int playback(const struct Options *o, struct PlaySource *s) {
    struct Audio p={0};struct PlayPull pull={0};
    uint64_t period, packet, align, target;
    int status=1;
    if (!vive_play_audio_layout(s->rate,s->channels,&period,&packet,&align) ||
        !vive_play_seek_frame(o->start,s->rate,&target) || !play_source_seek(s,target,packet)) return 1;
    struct AudioRead input={s,packet};
    if (!open_audio(&p,s,period,(unsigned)(o->volume*SDL_MIX_MAXVOLUME/100)) ||
        !play_pull_start(&pull,read_audio,&input,!s->seekable)) goto done;
    const uint8_t *samples=NULL;size_t bytes=0;
    uint32_t next_stats=0;
    bool source_failed=false;
    for (;;) {
        bool seeked;
        if (!pump(&p,s,packet,&seeked)) break;
        if (interrupted) { status=0; break; }
        if (seeked) { samples=NULL;bytes=0; }
        SDL_LockAudioDevice(p.device);
        bool eof=p.eof, finished=p.drained, failed=p.failed;
        SDL_UnlockAudioDevice(p.device);
        if (failed) break;
        if (eof && (finished || !p.started) && (o->autoexit || source_failed)) { status=source_failed?1:0; break; }
        if (o->stats && SDL_TICKS_PASSED(SDL_GetTicks(),next_stats)) {
            fprintf(stderr,"audio-clock %.6f\n",audio_clock(&p)/1000000.0); next_stats=SDL_GetTicks()+100;
        }
        if (p.paused || eof) { SDL_Delay(5); continue; }
        if (!bytes) {
            struct PlayPacket next={0};uint64_t allowed;
            enum PlayPoll ready=play_pull_next(&pull,&next);
            if (ready==PLAY_PENDING) { SDL_Delay(2);continue; }
            if (ready==PLAY_ERROR) {
                source_failed=true;
                SDL_LockAudioDevice(p.device); p.eof=true; SDL_UnlockAudioDevice(p.device);
                continue;
            }
            samples=next.data;bytes=next.bytes;
            if (!play_in_range(next.pts,p.rate,1,o->start,o->duration,&allowed)) break;
            if (!bytes || !allowed) {
                SDL_LockAudioDevice(p.device); p.eof=true; SDL_UnlockAudioDevice(p.device);
                continue;
            }
        }
        size_t frames=append(&p,samples,bytes/(size_t)align);
        samples+=frames*align; bytes-=frames*align;
        if (!frames) SDL_Delay(2);
    }
done:
    play_pull_stop(&pull);
    if (p.device) SDL_CloseAudioDevice(p.device);
    free(p.ring);
    return status;
}

static bool time_value(const char *text, uint64_t *result) {
    return vive_play_duration((const uint8_t *)text,strlen(text),result);
}

static void show_usage(FILE *out) {
    fputs("usage: vive-ffplay [-nodisp] [-autoexit] [-f wav|flac"
#ifdef VIVE_PLAY_VIDEO
          "|yuv4mpegpipe"
#endif
          "] [-ss START] [-t DURATION] [-volume 0..100] INPUT\n",out);
}
static int usage(void) {
    show_usage(stderr);
    return 2;
}

int main(int argc, char **argv) {
    struct Options o={.volume=100,.duration=UINT64_MAX};
    for (int i=1;i<argc;i++) {
        const char *s=argv[i];
        if (!strcmp(s,"-h") || !strcmp(s,"-help") || !strcmp(s,"--help")) { show_usage(stdout);return 0; }
        if (!strcmp(s,"-version")) {
            SDL_version v;SDL_GetVersion(&v);
            const char *mode=
#ifdef VIVE_PLAY_CHECKED_COLOR
                "checked planar RGB";
#elif defined(VIVE_PLAY_VIDEO)
                "native libswscale fallback";
#else
                "audio only";
#endif
            printf("vive-ffplay (SDL %u.%u.%u; %s)\n",v.major,v.minor,v.patch,mode);return 0;
        }
        if (!strcmp(s,"-nodisp")) o.nodisp=true;
        else if (!strcmp(s,"-autoexit")) o.autoexit=true;
        else if (!strcmp(s,"-stats")) o.stats=true;
        else if (!strcmp(s,"-nostats")) o.stats=false;
        else if (!strcmp(s,"-an")) o.an=true;
        else if (!strcmp(s,"-vn")) o.vn=true;
        else if (!strcmp(s,"-hide_banner") || !strcmp(s,"-sn")) continue;
        else if ((!strcmp(s,"-v") || !strcmp(s,"-loglevel")) && i+1<argc && !strcmp(argv[i+1],"error")) { ++i; }
        else if (!strcmp(s,"-f") && i+1<argc) o.format=argv[++i];
        else if (!strcmp(s,"-ss") && i+1<argc) { if (!time_value(argv[++i],&o.start)) return usage(); }
        else if (!strcmp(s,"-t") && i+1<argc) { if (!time_value(argv[++i],&o.duration)) return usage(); }
        else if (!strcmp(s,"-volume") && i+1<argc) {
            char *end; errno=0; const char *arg=argv[++i]; long v=strtol(arg,&end,10);
            if (end==arg || *end || errno || v<INT32_MIN || v>INT32_MAX) return usage();
            o.volume=v<0?0:v>100?100:(int)v;
        } else if (!strcmp(s,"-i") && i+1<argc && !o.name) o.name=argv[++i];
        else if (!o.name && (*s!='-' || !strcmp(s,"-"))) o.name=s;
        else return usage();
    }
    if (!o.name || (o.format && strcmp(o.format,"wav") && strcmp(o.format,"flac")
#ifdef VIVE_PLAY_VIDEO
        && strcmp(o.format,"yuv4mpegpipe")
#endif
       )) return usage();
    bool pipe=!strcmp(o.name,"-") || !strcmp(o.name,"pipe:0");
    FILE *file=pipe?stdin:fopen(o.name,"rb");
    if (!file) { perror(o.name); return 1; }
    struct PlaySource source={0};int status=1;
    SDL_Window *window=NULL;
    SDL_SetMainReady();
    /* The standalone player owns SDL's process-wide D-Bus connection. */
    SDL_SetHintWithPriority(SDL_HINT_SHUTDOWN_DBUS_ON_QUIT,"1",SDL_HINT_DEFAULT);
    struct sigaction act={0};act.sa_handler=interrupt;sigemptyset(&act.sa_mask);
    sigaction(SIGINT,&act,NULL);sigaction(SIGTERM,&act,NULL);
#ifdef VIVE_PLAY_VIDEO
    if (!o.format && !pipe) {
        uint8_t tag[9];
        if(pread(fileno(file),tag,sizeof tag,0)==sizeof tag && !memcmp(tag,"YUV4MPEG2",9)) o.format="yuv4mpegpipe";
    }
    if (o.format && !strcmp(o.format,"yuv4mpegpipe")) {
        if (!o.vn && !o.nodisp && !SDL_Init(SDL_INIT_VIDEO|SDL_INIT_TIMER|SDL_INIT_EVENTS))
            status=play_video(file,o.name,o.start,o.duration,o.autoexit,o.stats,&interrupted);
        goto done;
    }
#endif
    if (o.an) goto done;
    if (!play_source_open(&source,file,o.format)) goto done;
    if (SDL_Init(SDL_INIT_AUDIO|SDL_INIT_TIMER|SDL_INIT_EVENTS|(o.nodisp?0:SDL_INIT_VIDEO))) goto done;
    if (!o.nodisp && !(window=SDL_CreateWindow(o.name,SDL_WINDOWPOS_UNDEFINED,SDL_WINDOWPOS_UNDEFINED,640,180,0)))
        goto done;
    status=playback(&o,&source);
done:
    if (status) fprintf(stderr,"playback failed: %s\n",SDL_GetError()[0]?SDL_GetError():"invalid or unavailable input");
    if(window) SDL_DestroyWindow(window);
    SDL_Quit();play_source_close(&source);
    if(file!=stdin) fclose(file);
    return status;
}
