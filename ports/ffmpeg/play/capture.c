/* Test-only probe for the callback actually installed on an SDL audio device.
 * It leaves the requested format, returned device and playback backend intact. */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static SDL_AudioCallback cb;
static void *userdata;
static int raw=-1, ledger=-1;
static unsigned callbacks, video_updates;
static uint64_t usec(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint64_t)t.tv_sec*1000000+(uint64_t)t.tv_nsec/1000;
}
static void captured(void *arg, Uint8 *samples, int length) {
    (void)arg;
    uint64_t begin=usec();
    cb(userdata,samples,length);
    int n=0;
    while(n<length) {
        ssize_t k=write(raw,samples+n,(size_t)(length-n));
        if(k<0 && errno==EINTR) continue;
        if(k<=0) _exit(99);
        n+=(int)k;
    }
    dprintf(ledger,"callback %u %" PRIu64 " %" PRIu64 " %d\n",++callbacks,begin,usec(),length);
}
static Uint32 push(Uint32 interval, void *arg) {
    (void)interval;
    SDL_Event e;
    SDL_zero(e);
    SDL_Keycode key=(SDL_Keycode)(intptr_t)arg;
    if (key==SDLK_q) e.type=SDL_QUIT;
    else { e.type=SDL_KEYDOWN; e.key.keysym.sym=key; }
    int result=SDL_PushEvent(&e);
    dprintf(ledger,"event %" PRIu64 " %d %d\n",usec(),(int)key,result);
    return 0;
}
static void events(void) {
    const char *event=getenv("VIVE_PLAY_EVENTS");
    while(event && *event) {
        char *end;
        unsigned long ms=strtoul(event,&end,10);
        if(*end!=':' || !end[1]) _exit(98);
        char key=end[1];
        SDL_Keycode code=key=='l'?SDLK_LEFT:key=='r'?SDLK_RIGHT:key=='p'?SDLK_SPACE:SDLK_q;
        SDL_AddTimer((Uint32)ms,push,(void *)(intptr_t)code);
        event=end+2;
        if(*event==',') ++event;
    }
}
static int output(const char *base,const char *suffix) {
    char name[4096];
    if(snprintf(name,sizeof name,"%s.%s",base,suffix)>=(int)sizeof name) _exit(98);
    int f=open(name,O_CREAT|O_TRUNC|O_WRONLY,0600);
    if(f<0) _exit(98);
    return f;
}
typedef SDL_AudioDeviceID (*Open)(const char*,int,const SDL_AudioSpec*,SDL_AudioSpec*,int);
static SDL_AudioDeviceID capture_open(const char *device,int input,const SDL_AudioSpec *want,SDL_AudioSpec *got,int flags) {
#ifdef __APPLE__
    Open real_open=SDL_OpenAudioDevice;
#else
    Open real_open=(Open)dlsym(RTLD_NEXT,"SDL_OpenAudioDevice");
#endif
    if(!real_open) _exit(98);
    const char *path=getenv("VIVE_PLAY_CAPTURE");
    if(!path || input || !want->callback) return real_open(device,input,want,got,flags);
    raw=output(path,"raw");ledger=output(path,"tsv");
    SDL_AudioSpec traced=*want;
    cb=want->callback; userdata=want->userdata;
    traced.callback=captured; traced.userdata=NULL;
    SDL_AudioDeviceID id=real_open(device,input,&traced,got,flags);
    const SDL_AudioSpec *spec=got?got:want;
    dprintf(ledger,"open %" PRIu64 " %u %s %d %u %u %u\n",usec(),id,
            SDL_GetCurrentAudioDriver(),spec->freq,spec->channels,spec->samples,spec->format);
    if(id) events();
    return id;
}
/* Both software renderers pass RGB0 as SDL BGR888. Record only active RGB
 * values so codec padding, texture stride and the unused byte cannot mask a
 * color or frame-order mismatch. */
/* A failed conversion must unlock its texture too. Publish the sampled pixels
 * only when the player presents them. Both SDL upload paths use this observer. */
static struct {
    uint8_t *rgb;
    size_t size;
    uint64_t stamp;
    int width,height,pitch;
} pending;
static struct { SDL_Texture *texture; void *pixels; int pitch; } locked;

static void sample_texture(SDL_Texture *texture,const void *pixels,int pitch) {
    const char *path=getenv("VIVE_PLAY_CAPTURE");
    if(!path) return;
    int w,h;Uint32 format;
    if(SDL_QueryTexture(texture,&format,NULL,&w,&h) || format!=SDL_PIXELFORMAT_BGR888) _exit(97);
    if(raw<0) { raw=output(path,"rgb");ledger=output(path,"tsv");events(); }
    pending.stamp=usec();
    pending.width=w;pending.height=h;pending.pitch=pitch;
    pending.size=3*(size_t)w*h;
    free(pending.rgb);
    pending.rgb=malloc(pending.size);
    if(!pending.rgb) _exit(98);
    for(int y=0;y<h;y++) {
        const uint8_t *src=(const uint8_t *)pixels+(size_t)y*pitch;
        uint8_t *row=pending.rgb+3*(size_t)y*w;
        for(int x=0;x<w;x++) memcpy(row+3*x,src+4*x,3);
    }
}
__attribute__((destructor)) static void free_pending(void) { free(pending.rgb); }
static void publish_texture(void) {
    if(!pending.rgb) return;
    /* One write avoids stalling the render thread on tall, narrow frames. */
    if(write(raw,pending.rgb,pending.size)!=(ssize_t)pending.size) _exit(99);
    free(pending.rgb);pending.rgb=NULL;
    dprintf(ledger,"texture %u %" PRIu64 " %d %d %s %d\n",++video_updates,pending.stamp,
            pending.width,pending.height,SDL_GetPixelFormatName(SDL_PIXELFORMAT_BGR888),pending.pitch);
}
typedef int (*Update)(SDL_Texture*,const SDL_Rect*,const void*,int);
static int capture_texture(SDL_Texture *texture,const SDL_Rect *rect,const void *pixels,int pitch) {
#ifdef __APPLE__
    Update original=SDL_UpdateTexture;
#else
    Update original=(Update)dlsym(RTLD_NEXT,"SDL_UpdateTexture");
#endif
    int result=original(texture,rect,pixels,pitch);
    if(!result && !rect) sample_texture(texture,pixels,pitch);
    return result;
}
typedef int (*Lock)(SDL_Texture*,const SDL_Rect*,void**,int*);
static int capture_lock(SDL_Texture *texture,const SDL_Rect *rect,void **pixels,int *pitch) {
#ifdef __APPLE__
    Lock original=SDL_LockTexture;
#else
    Lock original=(Lock)dlsym(RTLD_NEXT,"SDL_LockTexture");
#endif
    int result=original(texture,rect,pixels,pitch);
    Uint32 format;
    if(!result && !rect && getenv("VIVE_PLAY_CAPTURE") && !SDL_QueryTexture(texture,&format,NULL,NULL,NULL) &&
       format==SDL_PIXELFORMAT_BGR888) {
        locked.texture=texture;locked.pixels=*pixels;locked.pitch=*pitch;
    }
    return result;
}
typedef void (*Unlock)(SDL_Texture*);
static void capture_unlock(SDL_Texture *texture) {
#ifdef __APPLE__
    Unlock original=SDL_UnlockTexture;
#else
    Unlock original=(Unlock)dlsym(RTLD_NEXT,"SDL_UnlockTexture");
#endif
    if(texture==locked.texture) {
        sample_texture(texture,locked.pixels,locked.pitch);
        locked.texture=NULL;
    }
    original(texture);
}
typedef void (*Present)(SDL_Renderer*);
static void capture_present(SDL_Renderer *renderer) {
    publish_texture();
#ifdef __APPLE__
    Present original=SDL_RenderPresent;
#else
    Present original=(Present)dlsym(RTLD_NEXT,"SDL_RenderPresent");
#endif
    static int screen=-1;static unsigned last;
    const char *path=getenv("VIVE_PLAY_CAPTURE");
    if(path && video_updates>last && getenv("VIVE_PLAY_READBACK")) {
        int w,h;
        if(SDL_GetRendererOutputSize(renderer,&w,&h)) _exit(97);
        size_t size=4*(size_t)w*(size_t)h;
        uint8_t *rgba=malloc(size);
        if(!rgba || SDL_RenderReadPixels(renderer,NULL,SDL_PIXELFORMAT_RGBA32,rgba,4*w)) _exit(97);
        if(screen<0) screen=output(path,"screen");
        if(write(screen,rgba,size)!=(ssize_t)size) _exit(99);
        free(rgba);last=video_updates;
        dprintf(ledger,"present %u %" PRIu64 " %d %d\n",last,usec(),w,h);
    }
    original(renderer);
}
#ifdef __APPLE__
__attribute__((used,section("__DATA,__interpose")))
static const struct { const void *replacement,*original; } interpose[]={
    {capture_open,SDL_OpenAudioDevice},{capture_texture,SDL_UpdateTexture},
    {capture_lock,SDL_LockTexture},{capture_unlock,SDL_UnlockTexture},{capture_present,SDL_RenderPresent}
};
#else
SDL_AudioDeviceID SDL_OpenAudioDevice(const char *device,int input,const SDL_AudioSpec *want,SDL_AudioSpec *got,int flags) {
    return capture_open(device,input,want,got,flags);
}
int SDL_UpdateTexture(SDL_Texture *texture,const SDL_Rect *rect,const void *pixels,int pitch) {
    return capture_texture(texture,rect,pixels,pitch);
}
int SDL_LockTexture(SDL_Texture *t,const SDL_Rect *r,void **p,int *pitch) {
    return capture_lock(t,r,p,pitch);
}
void SDL_UnlockTexture(SDL_Texture *t) { capture_unlock(t); }
void SDL_RenderPresent(SDL_Renderer *renderer) { capture_present(renderer); }
#endif
