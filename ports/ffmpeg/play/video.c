#define _POSIX_C_SOURCE 200809L
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include "video.h"
#include "range.h"
#include "pull.h"
#include <libavutil/frame.h>
#include <libswscale/swscale.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_y4m_select(const uint8_t*,size_t,uint8_t*,size_t,uint64_t*);
bool vive_y4m_size(uint64_t,uint64_t,uint64_t*);
bool vive_y4m_plane(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_y4m_frame(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t*);
bool vive_y4m_packet(const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_y4m_seek(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_video_window(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_video_stamp(uint64_t,uint64_t,uint64_t,uint64_t*);
bool vive_play_video_seek_tick(uint64_t,uint64_t,uint64_t,uint64_t*);

struct Video {
    FILE *file;
    SDL_Window *window;
    SDL_Renderer *renderer;
    SDL_Texture *texture;
    AVFrame *input, *rgb;
    SwsContext *scale;
    uint8_t *packet;
    uint64_t fn,fd,base,offset,size,planes[3];
    bool seekable;
};

/* Bound the I/O to exactly one line. The checked parser validates its bytes. */
static size_t line(FILE *f, uint8_t *buf, size_t limit,bool streaming) {
    size_t n=0;
    while(n<limit) {
        ssize_t got=play_read(f,buf+n,1,streaming);
        if(got!=1) return !n && !got ? 0 : SIZE_MAX;
        if(buf[n++]=='\n') return n;
    }
    return SIZE_MAX;
}
static uint32_t field(const uint8_t *p) {
    return (uint32_t)p[0]|(uint32_t)p[1]<<8|(uint32_t)p[2]<<16|(uint32_t)p[3]<<24;
}
static bool start_video(struct Video *v,const char *name) {
    uint8_t text[128], info[32];
    struct stat st;
    v->seekable=!fstat(fileno(v->file),&st) && S_ISREG(st.st_mode);
    size_t n=line(v->file,text,sizeof text,!v->seekable);
    if (!n || n==SIZE_MAX || !vive_y4m_select(text,n,info,sizeof info,&v->base) || v->base!=n) return false;
    int w=(int)field(info),h=(int)field(info+4);
    v->fn=field(info+8);v->fd=field(info+12);v->offset=v->base;
    if(!vive_y4m_size(w,h,&v->size)) return false;
    for(unsigned p=0;p<3;p++) if(!vive_y4m_plane(w,h,p,&v->planes[p])) return false;
    v->packet=malloc((size_t)v->size+80);
    v->input=av_frame_alloc(); v->rgb=av_frame_alloc(); v->scale=sws_alloc_context();
    if(!v->packet || !v->input || !v->rgb || !v->scale) return false;
    v->input->width=v->rgb->width=w;v->input->height=v->rgb->height=h;
    v->input->format=AV_PIX_FMT_YUV420P;v->rgb->format=AV_PIX_FMT_RGB0;
    v->input->sample_aspect_ratio=(AVRational){(int)field(info+16),(int)field(info+20)};
    /* ffplay's automatic scale filter clears chroma_location unless its user
     * set in_chroma_loc. The checked demuxer still validates C420 siting. */
    v->input->chroma_location=AVCHROMA_LOC_UNSPECIFIED;
    v->input->color_range=(enum AVColorRange)field(info+28);
    v->rgb->colorspace=AVCOL_SPC_RGB;v->rgb->color_range=AVCOL_RANGE_JPEG;
    if(av_frame_get_buffer(v->input,0)<0 || av_frame_get_buffer(v->rgb,0)<0) return false;
    /* The pinned converter can leave the last RGB pixel of an odd-width row
     * untouched (e.g. 31x18). Give that readable texture pixel a defined value. */
    for(int row=0;row<h;row++) memset(v->rgb->data[0]+row*v->rgb->linesize[0],0,(size_t)w*4);
    uint64_t display;
    if(!vive_play_video_window(w,field(info+16),field(info+20),&display)) return false;
    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY,"linear");
    v->window=SDL_CreateWindow(name,SDL_WINDOWPOS_UNDEFINED,SDL_WINDOWPOS_UNDEFINED,(int)display,h,0);
    if(!v->window) return false;
    v->renderer=SDL_CreateRenderer(v->window,-1,0);
    if(!v->renderer) return false;
    v->texture=SDL_CreateTexture(v->renderer,SDL_PIXELFORMAT_BGR888,SDL_TEXTUREACCESS_STREAMING,w,h);
    return v->texture!=NULL;
}

/* FFplay's software SDL renderer advertises BGR888. Use the same native
 * swscale RGB0 conversion on this display boundary; no media timing or Y4M
 * parsing is delegated to a native demuxer. */
static bool present(struct Video *v,const uint8_t *data) {
    for(unsigned p=0;p<3;p++) {
        unsigned w=(unsigned)v->planes[p],h=(unsigned)(v->planes[p]>>32);
        for(unsigned row=0;row<h;row++,data+=w) memcpy(v->input->data[p]+row*v->input->linesize[p],data,w);
    }
    if(sws_scale_frame(v->scale,v->rgb,v->input)<0 ||
       SDL_UpdateTexture(v->texture,NULL,v->rgb->data[0],v->rgb->linesize[0]) ||
       SDL_RenderClear(v->renderer) || SDL_RenderCopy(v->renderer,v->texture,NULL,NULL)) return false;
    SDL_RenderPresent(v->renderer);
    return true;
}
static bool seek_video(struct Video *v,uint64_t micros) {
    uint64_t tick,pos;
    if(!vive_play_video_seek_tick(micros,v->fn,v->fd,&tick) ||
       !vive_y4m_seek(v->base,v->size,tick,1,&pos)) return false;
    if(v->seekable) {
        if(fseeko(v->file,(off_t)pos,SEEK_SET)) return false;
    } else {
        if(pos<v->offset) return false;
        uint64_t bytes=pos-v->offset;
        while(bytes) {
            size_t n=bytes>v->size?(size_t)v->size:(size_t)bytes;
            ssize_t got=play_read(v->file,v->packet,n,true);
            if(got!=(ssize_t)n) {
                if(got<0) return false;
                /* A clamped forward byte seek can consume the entire pipe.
                 * Its next packet is EOF, just as in ffplay after that seek. */
                v->offset=pos; return true;
            }
            bytes-=n;
        }
    }
    v->offset=pos;
    return true;
}
static bool read_video(void *opaque,struct PlayPacket *out) {
    struct Video *v=opaque;
    size_t line_len=line(v->file,v->packet,80,!v->seekable);
    if(!line_len) { out->bytes=0;return true; }
    uint64_t payload;
    if(line_len==SIZE_MAX || play_read(v->file,v->packet+line_len,(size_t)v->size,!v->seekable)!=(ssize_t)v->size ||
       !vive_y4m_frame(v->packet,line_len+(size_t)v->size,0,v->size,&payload) ||
       !vive_y4m_packet(v->packet,line_len,v->base,v->offset,v->size,&out->pts)) return false;
    v->offset+=line_len+v->size;
    out->data=v->packet+payload;out->bytes=(size_t)v->size;
    return true;
}
static uint64_t now_us(void) {
    uint64_t counter=SDL_GetPerformanceCounter(), freq=SDL_GetPerformanceFrequency();
    return counter/freq*1000000+(counter%freq)*1000000/freq;
}

int play_video(FILE *file,const char *name,uint64_t start,uint64_t duration,
               bool autoexit,bool stats,volatile sig_atomic_t *interrupted) {
    struct Video v={.file=file};struct PlayPull pull={0};
    int status=1;
    if(!start_video(&v,name)) goto done;
    SDL_ClearError();
    if((start && !seek_video(&v,start)) || !play_pull_start(&pull,read_video,&v,!v.seekable)) goto done;
    bool eof=false,paused=false,pending=false,anchored=false;
    uint64_t origin=0,base_stamp=0,stamp=0,paused_at=0;
    struct PlayPacket frame={0};
    for(;;) {
        SDL_Event e;
        while(SDL_PollEvent(&e)) {
            if(e.type==SDL_QUIT) *interrupted=1;
            if(e.type!=SDL_KEYDOWN) continue;
            SDL_Keycode key=e.key.keysym.sym;
            if(key==SDLK_q || key==SDLK_ESCAPE) *interrupted=1;
            if(key==SDLK_SPACE || key==SDLK_p) {
                uint64_t now=now_us();
                if(paused && anchored) origin+=now-paused_at;
                else paused_at=now;
                paused=!paused;
            }
            if((key==SDLK_LEFT || key==SDLK_RIGHT) && v.seekable) {
                uint64_t to=key==SDLK_RIGHT?stamp+10000000:(stamp<10000000?0:stamp-10000000);
                if(!seek_video(&v,to)) goto done;
                eof=pending=anchored=false;
            }
        }
        if(*interrupted || (eof && autoexit)) { status=0;break; }
        if(eof || paused) { SDL_Delay(5);continue; }
        if(!pending) {
            uint64_t allow;
            enum PlayPoll ready=play_pull_next(&pull,&frame);
            if(ready==PLAY_PENDING) { SDL_Delay(2);continue; }
            if(ready==PLAY_ERROR) goto done;
            if(!frame.bytes) { eof=true;continue; }
            if(!vive_play_video_stamp(frame.pts,v.fn,v.fd,&stamp) ||
               !play_in_range(frame.pts,v.fn,v.fd,start,duration,&allow)) goto done;
            if(!allow) { eof=true;continue; }
            if(!anchored) { origin=now_us();base_stamp=stamp;anchored=true; }
            pending=true;
        }
        if(now_us()-origin<stamp-base_stamp) { SDL_Delay(1);continue; }
        if(!present(&v,frame.data)) goto done;
        if(stats) fprintf(stderr,"video-clock %.6f\n",stamp/1000000.0);
        pending=false;
    }
done:
    play_pull_stop(&pull);
    SDL_DestroyTexture(v.texture);SDL_DestroyRenderer(v.renderer);SDL_DestroyWindow(v.window);
    av_frame_free(&v.input);av_frame_free(&v.rgb);sws_free_context(&v.scale);free(v.packet);
    return status;
}
