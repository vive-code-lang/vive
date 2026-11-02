#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fenv.h>
#include <pthread.h>
#include <xmmintrin.h>
#include <valgrind/callgrind.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <SDL2/SDL.h>
#include "libavutil/tx.h"
#include "libavutil/mem.h"

static unsigned refused, sent, presented;
static FILE *trace;
static char location[4096];
static FILE *file_for(const char *name,const char *mode)
{
    snprintf(location,sizeof(location),"%s/%s",getenv("S34_DIR"),name);
    FILE *fp=fopen(location,mode);if(!fp)abort();return fp;
}
static FILE *events(void)
{
    if(!trace){trace=file_for("trace.tsv","ab");setvbuf(trace,NULL,_IOLBF,0);}return trace;
}
static uintptr_t offset(void *return_pc)
{
    Dl_info d;if(!dladdr(return_pc,&d))return 0;return (uintptr_t)return_pc-(uintptr_t)d.dli_fbase;
}
static int refuse(const char *kind,uintptr_t site)
{
    const char *which=getenv("S34_REFUSE"),*at=getenv("S34_SITE");
    if(!refused&&which&&at&&!strcmp(kind,which)&&site==strtoull(at,NULL,16)){refused=1;return 1;}return 0;
}
extern void *__real_av_malloc_array(size_t,size_t);
void *__wrap_av_malloc_array(size_t n,size_t width)
{
    uintptr_t site=offset(__builtin_return_address(0));
    unsigned h=getenv("S34_FREQ")?strtoul(getenv("S34_FREQ"),NULL,10):64;
    if((n==h||n==h+1)&&width==16){
        const char *kind=n==h?"real":"complex";
        int fail=refuse(kind,site);void *answer=fail?NULL:__real_av_malloc_array(n,width);
        fprintf(events(),"allocation\t%s\t%"PRIxPTR"\t%zu\t%zu\t%d\t%d\n",kind,site,n,width,fail,!!answer);return answer;
    }
    return __real_av_malloc_array(n,width);
}
extern int __real_av_tx_init(AVTXContext **,av_tx_fn *,enum AVTXType,int,int,const void*,uint64_t);
static av_tx_fn original_transform;
static int fft_size;
static void transform(AVTXContext *ctx,void *out,void *in,ptrdiff_t stride)
{
    original_transform(ctx,out,in,stride);
    if (getenv("S34_TAPE")) {
        static FILE *input;
        if(!input) { input=fopen(getenv("S34_TAPE"),"rb"); if(!input)abort(); }
        if(fread(out,sizeof(AVComplexFloat),fft_size/2+1,input)!=(size_t)(fft_size/2+1)) abort();
    }

    FILE *f=file_for("bins.f32","ab");fwrite(out,sizeof(AVComplexFloat),fft_size/2+1,f);fclose(f);
    fprintf(events(),"transform\t%d\t%td\n",fft_size,stride);
}
int __wrap_av_tx_init(AVTXContext **ctx,av_tx_fn *fn,enum AVTXType type,int inv,int len,const void *scale,uint64_t flags)
{
    if(type!=AV_TX_FLOAT_RDFT||inv)return __real_av_tx_init(ctx,fn,type,inv,len,scale,flags);
    uintptr_t site=offset(__builtin_return_address(0));int fail=refuse("tx",site);
    int ret=fail?-ENOMEM:__real_av_tx_init(ctx,fn,type,inv,len,scale,flags);
    fprintf(events(),"avtx\t%"PRIxPTR"\t%d\t%d\t%d\t%d\n",site,len,ret,!!*ctx,!!*fn);
    if(ret>=0&&getenv("S34_BINS")){original_transform=*fn;fft_size=len;*fn=transform;}return ret;
}
extern int __real_SDL_LockTexture(SDL_Texture *,const SDL_Rect *,void **,int *);
extern void __real_SDL_UnlockTexture(SDL_Texture *);
#ifdef S34_CHECKED
extern bool __real_vive_play_spectrum_column(const uint8_t *, size_t, const uint8_t *, size_t,
                                              uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool __wrap_vive_play_spectrum_column(const uint8_t *l, size_t nl, const uint8_t *r, size_t nr,
                                      uint8_t *out, size_t nout, uint64_t h, uint64_t step, uint64_t nf, uint64_t channels, uint64_t big)
{
    bool ok = __real_vive_play_spectrum_column(l,nl,r,nr,out,nout,h,step,nf,channels,big);
    fprintf(events(),"admitted\t%lu\t%lu\t%lu\t%lu\t%d\t%d\n",h,step,nf,channels,ok,fetestexcept(FE_ALL_EXCEPT));
    return ok;
}
#endif
extern int __real_SDL_RenderCopy(SDL_Renderer *,SDL_Texture *,const SDL_Rect *,const SDL_Rect *);
extern void __real_SDL_RenderPresent(SDL_Renderer *);
static SDL_Texture *locked;
static uint8_t *start;
static int rows,pitch;
static unsigned columns, pause_started;
static fenv_t saved_env;
static unsigned saved_csr;
static int collecting;
static int requested_rounding(void) { return getenv("S34_ROUND") ? atoi(getenv("S34_ROUND")) : FE_TONEAREST; }
static void start_column(void)
{
    fegetenv(&saved_env); saved_csr=_mm_getcsr(); fesetround(requested_rounding());
    if (getenv("S34_FTZ")) _mm_setcsr(_mm_getcsr() | (1<<15) | (1<<6));
    feclearexcept(FE_ALL_EXCEPT);
    if(getenv("S34_STICKY")) feraiseexcept(FE_DIVBYZERO);
    fprintf(events(), "math-begin\t%u\t%d\t%u\t%d\n",columns,fegetround(),_mm_getcsr(),fetestexcept(FE_ALL_EXCEPT));
    if(getenv("S34_CALLGRIND")) { CALLGRIND_TOGGLE_COLLECT; collecting=1; }
}
static void end_column(void)
{
    if(collecting){CALLGRIND_TOGGLE_COLLECT; collecting=0;}
    fprintf(events(),"math-end\t%u\t%d\t%u\t%d\n",columns,fegetround(),_mm_getcsr(),fetestexcept(FE_ALL_EXCEPT));
    fesetenv(&saved_env); _mm_setcsr(saved_csr);
}
static void *pause_events(void *unused)
{
    SDL_Event e; memset(&e,0,sizeof(e)); e.type=SDL_KEYDOWN; e.key.state=SDL_PRESSED; e.key.keysym.sym=SDLK_SPACE;
    int pushed=SDL_PushEvent(&e); fprintf(events(),"send-space\t%d\n",pushed);
    for(unsigned i=0;i<3;i++){ SDL_Delay(30); memset(&e,0,sizeof(e));e.type=SDL_WINDOWEVENT;e.window.event=SDL_WINDOWEVENT_EXPOSED; pushed=SDL_PushEvent(&e); fprintf(events(),"send-expose\t%d\n",pushed); }
    SDL_Delay(30); memset(&e,0,sizeof(e)); e.type=SDL_KEYDOWN; e.key.state=SDL_PRESSED;e.key.keysym.sym=SDLK_SPACE;pushed=SDL_PushEvent(&e); fprintf(events(),"send-resume\t%d\n",pushed);
    return NULL;
}
int __wrap_SDL_LockTexture(SDL_Texture *tex,const SDL_Rect *rect,void **data,int *stride)
{
    uintptr_t pc=offset(__builtin_return_address(0));int column=rect&&rect->w==1;
    int fail=column&&refuse("lock",pc);
    int ret=fail?SDL_SetError("forced RDFT column lock"):__real_SDL_LockTexture(tex,rect,data,stride);
    if(column){fprintf(events(),"lock\t%"PRIxPTR"\t%d\t%d\t%d\t%d\n",pc,rect->x,rect->h,ret,ret?0:*stride);if(!ret){locked=tex;start=*data;rows=rect->h;pitch=*stride;columns++;start_column();}}
    return ret;
}
void __wrap_SDL_UnlockTexture(SDL_Texture *tex)
{
    if(locked&&tex==locked){end_column();FILE *f=file_for("columns.argb","ab");for(int y=0;y<rows;y++)fwrite(start+(size_t)y*pitch,4,1,f);fclose(f);fprintf(events(),"unlock\t%d\t%d\n",rows,pitch);locked=NULL;}
    __real_SDL_UnlockTexture(tex);
}
int __wrap_SDL_RenderCopy(SDL_Renderer *rr,SDL_Texture *t,const SDL_Rect *s,const SDL_Rect *d)
{
    static int copy_refused;
    int refused_copy=getenv("S34_COPY") && columns==3 && !copy_refused;
    int ret=refused_copy?SDL_SetError("observed original render-copy failure"):__real_SDL_RenderCopy(rr,t,s,d);
    if(refused_copy) { copy_refused=1; fprintf(events(),"refuse-copy\t%u\t%d\n",columns,ret); }
    fprintf(events(),"copy\t%d\n",ret);return ret;
}
void __wrap_SDL_RenderPresent(SDL_Renderer *rr)
{
    __real_SDL_RenderPresent(rr);++presented;
    if (columns>=4 && !pause_started && getenv("S34_PAUSE")) { pthread_t t; pause_started=1; if(pthread_create(&t,NULL,pause_events,NULL)) abort(); pthread_detach(t); }
    if (getenv("S34_LIMIT") && columns==(unsigned)atoi(getenv("S34_LIMIT")) && !sent) { SDL_Event e={0};e.type=SDL_QUIT;int rc=SDL_PushEvent(&e);fprintf(events(),"limit-quit\t%u\t%d\n",columns,rc);sent=1; }
    if(refused&&!sent&&getenv("S34_RETRY")){
        SDL_Event key={0};key.type=SDL_KEYDOWN;key.key.state=SDL_PRESSED;key.key.keysym.sym=SDLK_w;
        int rc=SDL_PushEvent(&key);fprintf(events(),"retry-W\t%u\t%d\n",presented,rc);sent=1;
    }
}
extern int __real_SDL_PeepEvents(SDL_Event *,int,SDL_eventaction,Uint32,Uint32);
int __wrap_SDL_PeepEvents(SDL_Event *events_out,int count,SDL_eventaction action,Uint32 low,Uint32 high)
{
    int n=__real_SDL_PeepEvents(events_out,count,action,low,high);
    if(action==SDL_GETEVENT&&events_out)
        for(int i=0;i<n;i++)if(events_out[i].type==SDL_WINDOWEVENT && events_out[i].window.event==SDL_WINDOWEVENT_EXPOSED) fprintf(events(),"read-expose\t%u\n",presented);else if(events_out[i].type==SDL_KEYDOWN)
            fprintf(events(),"read-key\t%d\t%u\n",events_out[i].key.keysym.sym,presented);
    return n;
}
