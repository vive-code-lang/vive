#define _GNU_SOURCE
#include <SDL2/SDL.h>
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "screen-tap.h"

#define NEXT(fn) ((__typeof__(&fn))dlsym(RTLD_NEXT,#fn))
static SDL_Window *current_window;
static FILE *journal,*pixels,*pcm;
static unsigned frame_no, fills, copies, images;
static SDL_AudioCallback saved_audio;
static void *saved_data;

static uint64_t usecs(void)
{
    struct timespec ts;clock_gettime(CLOCK_MONOTONIC,&ts);
    return (uint64_t)ts.tv_sec*1000000+ts.tv_nsec/1000;
}
static FILE *record(void)
{
    if(!journal){journal=fopen(getenv("S25_LOG"),"w");pixels=fopen(getenv("S25_RGBA"),"wb");}
    return journal;
}
static struct ScreenTap *observation(SDL_Window *w)
{
    return w ? SDL_GetWindowData(w,"s25-window-state") : NULL;
}
static void geometry(FILE *f,SDL_Window *win)
{
    int w=0,h=0,x=0,y=0;
    if(win){SDL_GetWindowSize(win,&w,&h);SDL_GetWindowPosition(win,&x,&y);}
    struct ScreenTap *t=observation(win);
    fprintf(f,"\t%d\t%d\t%d\t%d\t%u\t%d\t%d",w,h,x,y,win?SDL_GetWindowFlags(win):0,
            t?*t->width:-9999,t?*t->height:-9999);
}
SDL_Window *SDL_CreateWindow(const char *title,int x,int y,int w,int h,Uint32 flags)
{
    SDL_Window *win=NEXT(SDL_CreateWindow)(title,x,y,w,h,flags);current_window=win;
    FILE *f=record();fprintf(f,"window\t%"PRIu64"\t%s\t%d\t%d\t%d\t%d\t%u",usecs(),title?title:"",x,y,w,h,flags);
    geometry(f,win);fputc('\n',f);return win;
}
void SDL_SetWindowTitle(SDL_Window *win,const char *title)
{
    NEXT(SDL_SetWindowTitle)(win,title);FILE *f=record();
    fprintf(f,"title\t%"PRIu64"\t%s\t%s",usecs(),title?title:"",SDL_GetWindowTitle(win));geometry(f,win);fputc('\n',f);
}
void SDL_SetWindowSize(SDL_Window *win,int w,int h)
{
    NEXT(SDL_SetWindowSize)(win,w,h);FILE *f=record();
    fprintf(f,"size\t%"PRIu64"\t%d\t%d",usecs(),w,h);geometry(f,win);fputc('\n',f);
}
void SDL_SetWindowPosition(SDL_Window *win,int x,int y)
{
    NEXT(SDL_SetWindowPosition)(win,x,y);struct ScreenTap *t=observation(win);
    if(t && t->after_position)t->after_position(t->state);
    FILE *f=record();fprintf(f,"position\t%"PRIu64"\t%d\t%d",usecs(),x,y);geometry(f,win);fputc('\n',f);
}
int SDL_SetWindowFullscreen(SDL_Window *win,Uint32 mode)
{
    int result=(mode && getenv("S25_REFUSE_FULLSCREEN"))?SDL_SetError("injected fullscreen refusal"):NEXT(SDL_SetWindowFullscreen)(win,mode);
    FILE *f=record();fprintf(f,"fullscreen\t%"PRIu64"\t%u\t%d",usecs(),mode,result);geometry(f,win);fputc('\n',f);return result;
}
void SDL_ShowWindow(SDL_Window *win)
{
    NEXT(SDL_ShowWindow)(win);FILE *f=record();fprintf(f,"show\t%"PRIu64,usecs());geometry(f,win);fputc('\n',f);
}
int SDL_SetRenderDrawColor(SDL_Renderer *r,Uint8 red,Uint8 green,Uint8 blue,Uint8 alpha)
{
    int rc=NEXT(SDL_SetRenderDrawColor)(r,red,green,blue,alpha);
    if(!red && !green && !blue && alpha==255){FILE *f=record();fprintf(f,"black\t%"PRIu64"\t%d",usecs(),rc);geometry(f,current_window);fputc('\n',f);}
    return rc;
}
int SDL_RenderClear(SDL_Renderer *r)
{
    int rc=getenv("S25_REFUSE_CLEAR")?SDL_SetError("injected clear refusal"):NEXT(SDL_RenderClear)(r);
    struct ScreenTap *t=observation(current_window);if(t&&t->after_clear)t->after_clear(t->state);
    FILE *f=record();fprintf(f,"clear\t%"PRIu64"\t%d",usecs(),rc);geometry(f,current_window);fputc('\n',f);return rc;
}
int SDL_RenderFillRect(SDL_Renderer *r,const SDL_Rect *rect){++fills;return NEXT(SDL_RenderFillRect)(r,rect);}
int SDL_RenderFillRects(SDL_Renderer *r,const SDL_Rect *rect,int n){fills+=(unsigned)n;return NEXT(SDL_RenderFillRects)(r,rect,n);}
int SDL_RenderCopy(SDL_Renderer *r,SDL_Texture *t,const SDL_Rect *a,const SDL_Rect *b){++copies;return NEXT(SDL_RenderCopy)(r,t,a,b);}
int SDL_RenderCopyEx(SDL_Renderer *r,SDL_Texture *t,const SDL_Rect *a,const SDL_Rect *b,double angle,const SDL_Point *center,SDL_RendererFlip flip)
{++images;return NEXT(SDL_RenderCopyEx)(r,t,a,b,angle,center,flip);}
void SDL_RenderPresent(SDL_Renderer *r)
{
    FILE *f=record();int w=0,h=0;SDL_GetRendererOutputSize(r,&w,&h);size_t n=(size_t)w*h,bytes=n*4;
    unsigned char *p=malloc(bytes);if (!p||SDL_RenderReadPixels(r,NULL,SDL_PIXELFORMAT_RGBA32,p,w*4)<0)abort();
    unsigned lit=0;for(size_t i=0;i<n;i++)if(p[4*i]||p[4*i+1]||p[4*i+2])++lit;
    unsigned char *q=p+((size_t)(h/2)*w+w/2)*4;
    fprintf(f,"present\t%"PRIu64"\t%u\t%d\t%d\t%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u",usecs(),++frame_no,w,h,lit,q[0],q[1],q[2],q[3],fills,copies,images);
    geometry(f,current_window);fputc('\n',f);fwrite(p,1,bytes,pixels);free(p);
    fills=copies=images=0;NEXT(SDL_RenderPresent)(r);
}
static void capture_audio(void *unused,Uint8 *out,int n)
{
    saved_audio(saved_data,out,n);if(pcm)fwrite(out,1,(size_t)n,pcm);
}
SDL_AudioDeviceID SDL_OpenAudioDevice(const char *name,int capturing,const SDL_AudioSpec *want,SDL_AudioSpec *got,int changes)
{
    if(capturing||!want->callback||!getenv("S25_PCM"))return NEXT(SDL_OpenAudioDevice)(name,capturing,want,got,changes);
    SDL_AudioSpec observed=*want;saved_audio=want->callback;saved_data=want->userdata;
    observed.callback=capture_audio;observed.userdata=NULL;if(!pcm)pcm=fopen(getenv("S25_PCM"),"wb");
    SDL_AudioDeviceID dev=NEXT(SDL_OpenAudioDevice)(name,capturing,&observed,got,changes);
    FILE *f=record();fprintf(f,"audio-device\t%"PRIu64"\t%u\t%d\t%u\t%u\n",usecs(),!!dev,got?got->freq:0,got?got->channels:0,got?got->format:0);return dev;
}
__attribute__((destructor))static void finish(void){if(journal)fclose(journal);if(pixels)fclose(pixels);if(pcm)fclose(pcm);}
