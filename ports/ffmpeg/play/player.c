#define _POSIX_C_SOURCE 200809L
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include "source.h"
#include "device.h"
#include "../fftools/argv.h"
#ifdef VIVE_PLAY_VIDEO
#include "video.h"
#endif
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct Options {
    const char *name;
    uint64_t format, start, duration;
    int volume;
    bool autoexit, nodisp, stats;
};

/* SDL supplies these bytes under its audio-device lock. Surface owns the
 * queue layout, packet splits, sample clocks and drain transitions. */
struct Audio {
    SDL_AudioDeviceID device;
    uint8_t *ring;
    uint8_t queue[45];
    uint64_t capacity, period, rate, align;
    unsigned volume;
    bool failed;
};

bool vive_play_queue_origin(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_play_queue_take(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                          uint64_t *,uint64_t *,uint64_t *);
bool vive_play_queue_append(uint8_t *,size_t,uint8_t *,size_t,const uint8_t *,size_t,uint64_t,
                            uint64_t *,uint64_t *);
bool vive_play_queue_clock(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_play_queue_status(const uint8_t *,size_t,uint64_t *,uint64_t *);
bool vive_play_queue_end(uint8_t *,size_t);
bool vive_play_queue_pause(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static void mix(struct Audio *p, uint8_t *dst, const uint8_t *src, size_t n) {
    if (p->volume == SDL_MIX_MAXVOLUME) memcpy(dst,src,n);
    else if (p->volume) SDL_MixAudioFormat(dst,src,AUDIO_S16SYS,(Uint32)n,(int)p->volume);
}

static void audio_callback(void *opaque, Uint8 *dst, int len) {
    struct Audio *p=opaque;
    uint64_t offset, first, second;
    memset(dst,0,(size_t)len);
    if (!vive_play_queue_take(p->queue,sizeof p->queue,p->capacity,p->align,(unsigned)len,
                             p->period,p->rate,SDL_GetPerformanceCounter(),&offset,&first,&second)) {
        p->failed=true; return;
    }
    if (first) mix(p,dst,p->ring+offset,(size_t)first);
    if (second) mix(p,dst+first,p->ring,(size_t)second);
}

static bool set_origin(struct Audio *p, uint64_t target) {
    SDL_LockAudioDevice(p->device);
    bool ok=vive_play_queue_origin(p->queue,sizeof p->queue,target,p->period,p->rate,
                                   SDL_GetPerformanceCounter());
    SDL_UnlockAudioDevice(p->device);
    return ok;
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
    return set_origin(p,s->frame);
}

bool ffplay_audio_status(uint64_t device,uint64_t *started,uint64_t *drained) {
    struct Audio *p=(void *)(uintptr_t)device;
    SDL_LockAudioDevice(p->device);
    bool ok=!p->failed && vive_play_queue_status(p->queue,sizeof p->queue,started,drained);
    SDL_UnlockAudioDevice(p->device);
    return ok;
}

bool ffplay_audio_eof(uint64_t device) {
    struct Audio *p=(void *)(uintptr_t)device;
    SDL_LockAudioDevice(p->device);
    bool ok=vive_play_queue_end(p->queue,sizeof p->queue);
    SDL_UnlockAudioDevice(p->device);
    return ok;
}

bool ffplay_audio_clock(uint64_t device,uint64_t *micros) {
    struct Audio *p=(void *)(uintptr_t)device;
    SDL_LockAudioDevice(p->device);
    bool ok=vive_play_queue_clock(p->queue,sizeof p->queue,SDL_GetPerformanceCounter(),
                                  SDL_GetPerformanceFrequency(),micros);
    SDL_UnlockAudioDevice(p->device);
    return ok;
}

bool ffplay_audio_pause(uint64_t device,uint64_t paused) {
    struct Audio *p=(void *)(uintptr_t)device;
    uint64_t resume;
    SDL_PauseAudioDevice(p->device,1);
    bool ok=vive_play_queue_pause(p->queue,sizeof p->queue,paused,SDL_GetPerformanceCounter(),
                                  SDL_GetPerformanceFrequency(),&resume);
    if (ok && resume) SDL_PauseAudioDevice(p->device,0);
    return ok;
}

bool ffplay_audio_seek(uint64_t device,uint64_t source,uint64_t target,uint64_t packet) {
    struct PlaySource *s=(void *)(uintptr_t)source;
    return play_source_seek(s,target,packet) && set_origin((void *)(uintptr_t)device,s->frame);
}

bool ffplay_audio_append(uint64_t device,uint64_t input,uint64_t offset,uint64_t frames,uint64_t *written) {
    struct Audio *p=(void *)(uintptr_t)device;
    struct PlayInput *stream=(void *)(uintptr_t)input;
    uint64_t start;
    SDL_LockAudioDevice(p->device);
    bool ok=vive_play_queue_append(p->queue,sizeof p->queue,p->ring,(size_t)(p->capacity*p->align),
                                   stream->packet.data+offset*p->align,(size_t)(frames*p->align),
                                   p->align,written,&start);
    SDL_UnlockAudioDevice(p->device);
    if (ok && start) SDL_PauseAudioDevice(p->device,0);
    return ok;
}

bool ffplay_audio_stats(uint64_t device) {
    uint64_t micros;
    if (!ffplay_audio_clock(device,&micros)) return false;
    fprintf(stderr,"audio-clock %.6f\n",(int64_t)micros/1000000.0);
    return true;
}

struct AudioRead { struct PlaySource *source;uint64_t packet; };
static bool read_audio(void *opaque,struct PlayPacket *out) {
    struct AudioRead *r=opaque;
    return play_source_packet(r->source,r->packet,&out->data,&out->bytes,&out->pts);
}

static int playback(const struct Options *o, struct PlaySource *s) {
    struct Audio p={0};struct PlayInput stream={0};
    uint64_t period, packet, align, target;
    int status=1;
    if (!vive_play_audio_layout(s->rate,s->channels,&period,&packet,&align) ||
        !vive_play_seek_frame(o->start,s->rate,&target) || !play_source_seek(s,target,packet)) return 1;
    struct AudioRead input={s,packet};
    if (!open_audio(&p,s,period,(unsigned)(o->volume*SDL_MIX_MAXVOLUME/100)) ||
        !play_pull_start(&stream.pull,read_audio,&input,!s->seekable)) goto done;
    status=!vive_play_audio_run((uintptr_t)&p,(uintptr_t)s,(uintptr_t)&stream,s->rate,packet,align,
                                o->start,o->duration,o->autoexit,o->stats,s->seekable && !s->compressed);
done:
    play_pull_stop(&stream.pull);
    if (p.device) SDL_CloseAudioDevice(p.device);
    free(p.ring);
    return status;
}

bool vive_play_options(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,
                       uint64_t *,uint64_t *,uint64_t *,uint64_t *);

static void show_usage(FILE *out) {
    fputs("usage: vive-ffplay [-nodisp] [-autoexit] [-f wav|flac"
#ifdef VIVE_PLAY_VIDEO
          "|yuv4mpegpipe"
#endif
          "] [-ss START] [-t DURATION] [-volume 0..100] INPUT\n",out);
}
static void show_version(void) {
    SDL_version v;SDL_GetVersion(&v);
    const char *mode=
#ifdef VIVE_PLAY_CHECKED_COLOR
        "checked planar RGB";
#elif defined(VIVE_PLAY_VIDEO)
        "native libswscale fallback";
#else
        "audio only";
#endif
    printf("vive-ffplay (SDL %u.%u.%u; %s)\n",v.major,v.minor,v.patch,mode);
}

int main(int argc, char **argv) {
#ifdef VIVE_PLAY_VIDEO
    const uint64_t last_format=PLAY_FORMAT_Y4M;
#else
    const uint64_t last_format=PLAY_FORMAT_FLAC;
#endif
    struct FFViveArgs args;
    if (!ff_vive_pack_args(argc,argv,&args)) { perror("argv"); return 1; }
    uint64_t mode, path, format, start, duration, volume, flags;
    bool parsed=vive_play_options(args.data,args.size,last_format,
                                  &mode,&path,&format,&start,&duration,&volume,&flags);
    free(args.data);
    if (!parsed) { show_usage(stderr); return 2; }
    if (mode==1) { show_usage(stdout); return 0; }
    if (mode==2) { show_version(); return 0; }
    struct Options o={.name=argv[path],.format=format,.start=start,.duration=duration,
                      .volume=(int)volume,.nodisp=flags&1,.autoexit=flags&2,.stats=flags&4};
    bool pipe=(flags&32)!=0;
    FILE *file=pipe?stdin:fopen(o.name,"rb");
    if (!file) { perror(o.name); return 1; }
    struct PlaySource source={0};int status=1;
    SDL_Window *window=NULL;
    SDL_SetMainReady();
    /* The standalone player owns SDL's process-wide D-Bus connection. */
    SDL_SetHintWithPriority(SDL_HINT_SHUTDOWN_DBUS_ON_QUIT,"1",SDL_HINT_DEFAULT);
    struct sigaction act={0};act.sa_handler=play_interrupt;sigemptyset(&act.sa_mask);
    sigaction(SIGINT,&act,NULL);sigaction(SIGTERM,&act,NULL);
    if (!play_select(file,o.format,last_format,flags,&o.format)) goto done;
#ifdef VIVE_PLAY_VIDEO
    if (o.format==PLAY_FORMAT_Y4M) {
        if (!SDL_Init(SDL_INIT_VIDEO|SDL_INIT_TIMER|SDL_INIT_EVENTS))
            status=play_video(file,o.name,o.start,o.duration,o.autoexit,o.stats);
        goto done;
    }
#endif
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
