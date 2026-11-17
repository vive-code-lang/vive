#define _POSIX_C_SOURCE 200809L
#define SDL_MAIN_HANDLED
#include <SDL.h>
#include "video.h"
#include "device.h"
#include "color.h"
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_play_video_header(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,
                            uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_play_video_position(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_play_video_packet(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);

struct Video {
    FILE *file;
    SDL_Window *window;
    SDL_Renderer *renderer;
    SDL_Texture *texture;
    struct PlayColor *color;
    uint8_t *packet;
    uint64_t fn,fd,base,offset,size;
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
static bool start_video(struct Video *v,const char *name) {
    uint8_t text[128], info[32];
    struct stat st;
    v->seekable=!fstat(fileno(v->file),&st) && S_ISREG(st.st_mode);
    size_t n=line(v->file,text,sizeof text,!v->seekable);
    uint64_t width,height,cw,ch,range,display;
    if (n==SIZE_MAX || !vive_play_video_header(text,n,info,sizeof info,&v->size,&width,&height,&v->fn,&v->fd,
                                               &cw,&ch,&range,&display)) return false;
    int w=(int)width,h=(int)height;
    v->base=v->offset=n;
    v->packet=malloc((size_t)v->size+80);
    if(!v->packet) return false;
    v->color=play_color_open(w,h,(int)cw,(int)ch,(unsigned)range);
    if(!v->color) return false;
    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY,"linear");
    v->window=SDL_CreateWindow(name,SDL_WINDOWPOS_UNDEFINED,SDL_WINDOWPOS_UNDEFINED,(int)display,h,0);
    if(!v->window) return false;
    v->renderer=SDL_CreateRenderer(v->window,-1,0);
    if(!v->renderer) return false;
    v->texture=SDL_CreateTexture(v->renderer,SDL_PIXELFORMAT_BGR888,SDL_TEXTUREACCESS_STREAMING,w,h);
    return v->texture!=NULL;
}

/* Both display converters supply RGB0 for FFplay's BGR888 SDL texture. */
static bool present(struct Video *v,const uint8_t *data) {
    if(!play_color_upload(v->color,v->texture,data,(size_t)v->size) ||
       SDL_RenderClear(v->renderer) || SDL_RenderCopy(v->renderer,v->texture,NULL,NULL)) return false;
    SDL_RenderPresent(v->renderer);
    return true;
}
bool ffplay_video_position_file(uint64_t input,uint64_t position) {
    struct Video *v=(void *)(uintptr_t)input;
    return !fseeko(v->file,(off_t)position,SEEK_SET);
}

bool ffplay_video_discard(uint64_t input,uint64_t count,uint64_t *got) {
    struct Video *v=(void *)(uintptr_t)input;
    ssize_t n=play_read(v->file,v->packet,(size_t)count,true);
    if (n<0) return false;
    *got=(uint64_t)n;
    return true;
}

bool ffplay_video_seek(uint64_t video,uint64_t micros) {
    struct Video *v=(void *)(uintptr_t)video;
    return vive_play_video_position(video,micros,v->fn,v->fd,v->base,v->size,v->offset,v->seekable,&v->offset);
}

static bool read_video(void *opaque,struct PlayPacket *out) {
    struct Video *v=opaque;
    size_t line_len=line(v->file,v->packet,80,!v->seekable);
    if(!line_len) { out->bytes=0;return true; }
    if(line_len==SIZE_MAX || play_read(v->file,v->packet+line_len,(size_t)v->size,!v->seekable)!=(ssize_t)v->size ||
       !vive_play_video_packet(v->packet,line_len,v->base,v->offset,v->size,&out->pts,&v->offset)) return false;
    out->data=v->packet+line_len;out->bytes=(size_t)v->size;
    return true;
}

bool ffplay_video_present(uint64_t video,uint64_t input) {
    struct PlayInput *stream=(void *)(uintptr_t)input;
    return present((void *)(uintptr_t)video,stream->packet.data);
}

bool ffplay_video_stats(uint64_t stamp) {
    fprintf(stderr,"video-clock %.6f\n",stamp/1000000.0);
    return true;
}

int play_video(FILE *file,const char *name,uint64_t start,uint64_t duration,
               bool autoexit,bool stats) {
    struct Video v={.file=file};struct PlayInput stream={0};
    int status=1;
    if(!start_video(&v,name)) goto done;
    SDL_ClearError();
    if((start && !ffplay_video_seek((uintptr_t)&v,start)) || !play_pull_start(&stream.pull,read_video,&v,!v.seekable)) goto done;
    status=!vive_play_video_run((uintptr_t)&v,(uintptr_t)&stream,v.fn,v.fd,start,duration,autoexit,stats,v.seekable);
done:
    play_pull_stop(&stream.pull);
    SDL_DestroyTexture(v.texture);SDL_DestroyRenderer(v.renderer);SDL_DestroyWindow(v.window);
    play_color_close(v.color);free(v.packet);
    return status;
}
