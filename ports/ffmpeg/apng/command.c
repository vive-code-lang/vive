/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "command.h"
#include "apng.h"
#include "../media.h"
#include "../png_output.h"
#include "../png_file.h"
#include "../swscale/image_buffer.h"
#include <errno.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <sys/stat.h>

bool vive_apng_plan(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_apng_probe(const uint8_t *, size_t, uint64_t *);
bool vive_apng_pipe_count(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_apng_pipe_fix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_apng_mux_header(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);
bool vive_apng_mux_control(const uint8_t *,size_t,uint64_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_apng_frame(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_apng_fraction(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_apng_schedule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *);
bool vive_png_encode_chunk(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

struct Ratio { uint64_t num, den; };
struct Options {
    const char *src, *dst, *from, *to, *decoder, *encoder, *input_fmt, *output_fmt;
    struct Ratio rate, output_rate, final_delay;
    uint64_t w, h, limit, plays, default_fps, max_fps;
    unsigned pred;
    int sync; /* -1 muxer default, 0 CFR, 1 VFR, 2 passthrough */
    bool overwrite, adam, ignore_loop, xerror, demux_time, no_probe, copy_inkf, implicit_input;
};

static bool equal(const char *a, const char *b) { return a && !strcmp(a,b); }
static bool stdin_path(const char *s) { return equal(s,"-") || equal(s,"pipe:0"); }
static bool extension(const char *s) {
    const char *dot = s ? strrchr(s,'.') : NULL;
    return dot && !strcasecmp(dot,".apng");
}

static bool probe_file(const char *path) {
    if (!path) return false;
    if (stdin_path(path)) {
        int ch = fgetc(stdin);
        if (ch != EOF) ungetc(ch,stdin);
        return ch == 0x89;
    }
    struct stat st;
    if (stat(path,&st) || !S_ISREG(st.st_mode)) return false;
    struct Input in = {.file=fopen(path,"rb")};
    if (!in.file) return false;
    uint64_t found;
    bool ok = map_input(&in) && vive_apng_probe(in.base,in.size,&found);
    if (in.base) munmap((void *)in.base,in.size);
    fclose(in.file);
    return ok;
}

bool apng_command_requested(int argc, char **argv) {
    const char *src=NULL,*from=NULL,*to=NULL;
    for (int i=1; i+1<argc; ++i) {
        if (equal(argv[i],"-i")) src=argv[++i];
        else if (equal(argv[i],"-f")) { if (src) to=argv[++i]; else from=argv[++i]; }
        else if (equal(argv[i],"-c:v") || equal(argv[i],"-codec:v")) { if (equal(argv[++i],"apng")) return true; }
    }
    if (equal(from,"apng") || equal(to,"apng") || (!to && argc>1 && extension(argv[argc-1]))) return true;
    return !from && equal(to,"rawvideo") && (extension(src) || probe_file(src));
}

static bool integer(const char *s, char **end, uint64_t *result) {
    if (*s<'0' || *s>'9') return false;
    errno=0;
    *result=strtoull(s,end,10);
    return !errno;
}

static bool natural(const char *s, uint64_t limit, uint64_t *v) {
    char *end;
    return integer(s,&end,v) && !*end && *v<=limit;
}

static uint64_t gcd64(uint64_t a,uint64_t b);

static bool ratio(const char *s, struct Ratio *r) {
    char *end;
    if (!integer(s,&end,&r->num)) return false;
    r->den=1;
    if (*end=='/' || *end==':') {
        if (!integer(end+1,&end,&r->den)) return false;
    } else if (*end=='.') {
        for (++end; *end>='0' && *end<='9'; ++end) {
            if (r->num > (INT32_MAX-9)/10 || r->den > INT32_MAX/10) return false;
            r->num=r->num*10+(unsigned)(*end-'0'); r->den*=10;
        }
    }
    if(*end || !r->den || r->den>INT32_MAX || r->num>INT32_MAX) return false;
    uint64_t divisor=gcd64(r->num,r->den);
    r->num/=divisor; r->den/=divisor;
    return true;
}

static bool parse(struct Options *o, int argc, char **argv) {
    for (int i=1; i<argc; ++i) {
        const char *a=argv[i], *v=i+1<argc ? argv[i+1] : NULL;
        if (equal(a,"-y")) o->overwrite=true;
        else if (equal(a,"-n")) o->overwrite=false;
        else if (equal(a,"-xerror")) o->xerror=true;
        else if (equal(a,"-copyinkf")) o->copy_inkf=true;
        else if (equal(a,"-nofind_stream_info")) o->no_probe=true;
        else if (equal(a,"-nostdin") || equal(a,"-hide_banner")) continue;
        else if (v && equal(a,"-f")) { if(o->src) o->to=v; else o->from=v; ++i; }
        else if (v && equal(a,"-i") && !o->src) { o->src=v; ++i; }
        else if (v && (equal(a,"-c:v") || equal(a,"-codec:v"))) { if(o->src) o->encoder=v; else o->decoder=v; ++i; }
        else if (v && (equal(a,"-pixel_format") || equal(a,"-pix_fmt"))) {
            if (equal(v,"gray8")) v="gray";
            if(o->src) o->output_fmt=v; else o->input_fmt=v; ++i;
        } else if (v && !o->src && (equal(a,"-video_size") || equal(a,"-s"))) {
            char *end;
            if (!integer(v,&end,&o->w) || *end!='x' || !integer(end+1,&end,&o->h) || *end || !o->w || !o->h) return false;
            ++i;
        } else if (v && ((!o->src && equal(a,"-framerate")) || equal(a,"-r"))) {
            struct Ratio *rate=o->src ? &o->output_rate : &o->rate;
            if (!ratio(v,rate) || !rate->num) return false;
            ++i;
        } else if (v && !o->src && equal(a,"-ignore_loop")) {
            if (equal(v,"0") || equal(v,"false")) o->ignore_loop=false;
            else if (equal(v,"1") || equal(v,"true")) o->ignore_loop=true;
            else return false;
            ++i;
        } else if (v && !o->src && (equal(a,"-default_fps") || equal(a,"-max_fps"))) {
            if (!natural(v,INT32_MAX,equal(a,"-default_fps") ? &o->default_fps : &o->max_fps)) return false;
            ++i;
        } else if (v && o->src && equal(a,"-plays")) { if(!natural(v,65535,&o->plays)) return false; ++i; }
        else if (v && o->src && equal(a,"-final_delay")) {
            if(!ratio(v,&o->final_delay) || o->final_delay.num > 65535*o->final_delay.den) return false;
            ++i;
        } else if (v && o->src && (equal(a,"-frames:v") || equal(a,"-vframes"))) { if(!natural(v,INT64_MAX,&o->limit)) return false; ++i; }
        else if (v && o->src && equal(a,"-pred")) {
            static const char *const names[]={"none","sub","up","avg","paeth","mixed"};
            for(o->pred=0;o->pred<6;++o->pred) if(equal(v,names[o->pred]) || (v[0]=='0'+o->pred && !v[1])) break;
            if(o->pred==6) return false;
            ++i;
        } else if (v && o->src && equal(a,"-flags") && equal(v,"+ildct")) {o->adam=true; ++i;}
        else if (v && o->src && (equal(a,"-fps_mode") || equal(a,"-vsync"))) {
            if(equal(v,"passthrough") || equal(v,"0")) o->sync=2;
            else if(equal(v,"vfr") || equal(v,"2")) o->sync=1;
            else if(equal(v,"cfr") || equal(v,"1")) o->sync=0;
            else if(equal(v,"auto") || equal(v,"-1")) o->sync=-1;
            else return false;
            ++i;
        } else if (v && o->src && equal(a,"-enc_time_base") && equal(v,"demux")) {o->demux_time=true; ++i;}
        else if (v && (equal(a,"-v") || equal(a,"-loglevel")) && equal(v,"error")) ++i;
        else if (v && equal(a,"-map") && equal(v,"0:v:0")) ++i;
        else if (v && (equal(a,"-threads") || equal(a,"-threads:v")) && equal(v,"1")) ++i;
        else if (o->src && !o->dst && (a[0]!='-' || equal(a,"-"))) o->dst=a;
        else return false;
    }
    if (!o->from) { o->from="apng"; o->implicit_input=true; }
    if (!o->to && extension(o->dst)) o->to="apng";
    return o->src && o->dst && o->to &&
           ((equal(o->from,"apng") && (equal(o->to,"rawvideo") || equal(o->to,"apng"))) ||
            (equal(o->from,"rawvideo") && equal(o->to,"apng") && o->w && o->h)) &&
           (!o->decoder || equal(o->decoder,o->from)) && (!o->encoder || equal(o->encoder,o->to) ||
            (equal(o->encoder,"copy") && equal(o->from,"apng") && equal(o->to,"apng")));
}

struct Movie {
    uint8_t *pixels;
    struct ApngFrame *frames;
    uint64_t *offsets; /* Original packet bounds, allocated only for -c:v copy. */
    uint64_t w,h,count,plays,stride;
    const char *native;
    bool static_png;
};

static bool frame_size(const char *fmt,uint64_t w,uint64_t h,uint64_t *size) {
    static const struct { const char *name; unsigned bits; } formats[]={
        {"monob",1},{"monow",1},{"gray",8},{"gray16be",16},{"ya8",16},
        {"ya16be",32},{"rgb24",24},{"rgb48be",48},{"rgba",32},
    };
    if(!w || !h || w>0x4000000 || h>0x4000000 || w*h>0x4000000) return false;
    for(size_t i=0;i<sizeof formats/sizeof *formats;++i)
        if(equal(fmt,formats[i].name)) { *size=((w*formats[i].bits+7)/8)*h; return true; }
    return false;
}

static bool convert(struct Movie *m,const char *src,const char *dst) {
    if(equal(src,dst)) return true;
    uint64_t size;
    if(!frame_size(dst,m->w,m->h,&size) || m->count>SIZE_MAX/size) return false;
    uint8_t *all=malloc(m->count*size);
    if(!all) return false;
    bool ok=true;
    for(uint64_t i=0;ok && i<m->count;++i) {
        uint64_t n=m->stride;
        uint8_t *frame=malloc(n);
        if(!frame) {ok=false; break;}
        memcpy(frame,m->pixels+i*m->stride,n);
        ok=vive_reformat_image(&frame,&n,m->w,m->h,src,dst) && n==size;
        if(ok) memcpy(all+i*size,frame,size);
        free(frame);
    }
    if(!ok) {free(all); return false;}
    free(m->pixels); m->pixels=all; m->stride=size;
    return true;
}

static uint64_t ticks(uint64_t num,uint64_t den) { return (num*100000+den/2)/den; }

static bool read_raw(const struct Input *in,const struct Options *o,struct Movie *m) {
    const char *fmt=o->input_fmt;
    if(!fmt || !frame_size(fmt,o->w,o->h,&m->stride)) return false;
    m->w=o->w; m->h=o->h; m->plays=1; m->native=fmt;
    m->count=in->size/m->stride;
    if(in->size % m->stride && o->xerror && m->count<o->limit) return false;
    if(!m->count) return false;
    if(m->count>SIZE_MAX/sizeof *m->frames) return false;
    m->pixels=malloc(m->count*m->stride); m->frames=calloc(m->count,sizeof *m->frames);
    if(!m->pixels || !m->frames) return false;
    memcpy(m->pixels,in->base,m->count*m->stride);
    for(uint64_t i=0;i<m->count;++i) {
        if((i+1)>UINT64_MAX/100000/o->rate.den) return false;
        uint64_t pts=ticks(i*o->rate.den,o->rate.num), end=ticks((i+1)*o->rate.den,o->rate.num);
        m->frames[i]=(struct ApngFrame){.width=m->w,.height=m->h,.pts=pts,.duration=end-pts};
    }
    return convert(m,fmt,"rgba");
}

static const char *native_format(unsigned color,unsigned depth,bool key) {
    if(color==0) return key ? (depth==16?"ya16be":"ya8") : (depth==16?"gray16be":"gray");
    if(color==2) return key ? "rgba" : (depth==16?"rgb48be":"rgb24");
    if(color==4) return depth==16?"ya16be":"ya8";
    return "rgba";
}

/* A single-frame APNG mux produces static PNG. A subsequent automatic
 * input probe must read that file even when its extension remains .apng. */
static bool read_static(const struct Input *in,const struct Options *o,struct Movie *m) {
    uint64_t layout,interlace,palette,key,compressed,filtered,row,last,used;
    if(!vive_png_file_plan(in->base,in->size,&m->w,&m->h,&layout,&interlace,&palette,&key,
                           &compressed,&filtered,&row,&last)) return false;
    m->count=m->plays=1; m->stride=m->w*m->h*4; m->static_png=true;
    m->native=native_format(layout&255,layout>>8,key!=0);
    m->pixels=malloc(m->stride); m->frames=calloc(1,sizeof *m->frames);
    if(!m->pixels || !m->frames) return false;
    m->frames[0]=(struct ApngFrame){.width=m->w,.height=m->h,
                                    .duration=ticks(o->rate.den,o->rate.num)};
    return vive_png_file_decode_ffmpeg(in->base,in->size,m->pixels,m->stride,&used);
}

static bool read_animation(const struct Input *in,const struct Options *o,struct Movie *m) {
    const uint8_t *src=in->base;
    uint8_t *fixed=NULL;
    uint64_t at,count,used,first,idat,end,pal,trans,clear;
    bool ok=vive_apng_plan(src,in->size,&m->w,&m->h,&m->count,&m->plays,&first,&idat,&end,&pal,&trans,&clear);
    if(!ok && vive_apng_pipe_count(src,in->size,&at,&count)) {
        fixed=malloc(in->size);
        if(fixed) {
            memcpy(fixed,src,in->size); src=fixed;
            ok=vive_apng_pipe_fix(fixed,in->size,at,count,&used) &&
               vive_apng_plan(src,in->size,&m->w,&m->h,&m->count,&m->plays,&first,&idat,&end,&pal,&trans,&clear);
        }
    }
    if(!ok && o->implicit_input && !fixed) return read_static(in,o,m);
    bool copy=equal(o->encoder,"copy");
    if(ok) {
        m->stride=m->w*m->h*4;
        ok=m->count<=SIZE_MAX/sizeof *m->frames && (copy || m->count<=SIZE_MAX/m->stride);
    }
    if(ok) {
        m->frames=malloc(m->count*sizeof *m->frames);
        ok=m->frames!=NULL;
    }
    if(ok && copy) {
        /* Compressed stream copy needs only packet bounds and clocks. */
        m->offsets=malloc((m->count+1)*sizeof *m->offsets);
        ok=m->offsets!=NULL;
        for(uint64_t i=0;ok && i<m->count;++i) {
            struct ApngFrame *f=m->frames+i;
            uint64_t delay,ops,next;
            m->offsets[i]=first;
            ok=vive_apng_frame(src,in->size,first,&next,&f->width,&f->height,&f->x,&f->y,&delay,&ops,&f->duration);
            if(ok) {
                f->delay_num=delay>>16; f->delay_den=delay&65535;
                f->dispose=ops>>8; f->blend=ops&255;
                m->offsets[i+1]=next; first=next;
            }
        }
    } else if(ok) {
        m->pixels=malloc(m->stride*m->count);
        ok=m->pixels && apng_decode(src,in->size,m->pixels,m->stride*m->count,m->frames,m->count,&used);
    }
    if(ok) {
        m->native=native_format(src[25],src[24],trans!=0);
        uint64_t pts=0;
        for(uint64_t i=0;ok && i<m->count;++i) {
            struct ApngFrame *f=m->frames+i;
            uint64_t num=f->delay_num,den=f->delay_den ? f->delay_den : 100;
            if(!num || (o->max_fps && den/num>o->max_fps)) {num=1; den=o->default_fps;}
            /* apngdec stores the rounded duration in a signed 32-bit field.
             * A nonpositive duration carries no timestamp advance in the
             * stock CLI's demux/decoder path. The direct API retains the
             * unsigned PNG duration, including intervals longer than six hours. */
            uint32_t packet=den ? (uint32_t)ticks(num,den) : 0;
            f->pts=pts; f->duration=packet<=INT32_MAX ? packet : 0;
            ok=f->duration<=UINT64_MAX-pts;
            pts+=f->duration;
        }
    }
    free(fixed);
    return ok;
}

static uint64_t gcd64(uint64_t a,uint64_t b) {
    while(b) {uint64_t r=a%b; a=b; b=r;}
    return a;
}

static struct Ratio standard_rate(unsigned j) {
    static const unsigned high[]={80,120,240}, ntsc[]={24,30,60,12,15,48};
    if(j<360) return (struct Ratio){j+1,12};
    if(j<390) return (struct Ratio){j-329,1};
    if(j<393) return (struct Ratio){high[j-390],1};
    return (struct Ratio){ntsc[j-393]*1000,1001};
}

static double nearest_even(double x) {
    uint64_t i=(uint64_t)x;
    double fraction=x-i;
    return (double)(i+(fraction>0.5 || (fraction==0.5 && (i&1))));
}

/* FFmpeg probes a short prefix to choose the output encoding time base.
 * Measure how each standard rate fits packet positions at both half-tick
 * phases. A long, regular sequence can identify its rate directly by GCD. */
static struct Ratio common_rate(const struct Movie *m) {
    struct Ratio best={100000,1}, average=best;
    if(m->count<=2) return best;
    uint64_t n=0,sum=0,gcd=0;
    for(uint64_t i=0;i<m->count && n<20;++i) {
        if(i>=2 && sum>=500000) break;
        if(i>=2) sum+=m->frames[i].duration;
        if(i) ++n;
        if(i>=4) gcd=gcd64(gcd,m->frames[i-1].duration);
    }
    if(!sum || n<2) return best;
    double avg=(double)((n-1)*100000)/sum, avg_error=0.01, best_error=0.01;
    average=(struct Ratio){(n-1)*100000,sum};
    bool known=n>15 && gcd>200;
    if(known) best=(struct Ratio){100000,gcd};
    for(unsigned j=0;j<399;++j) {
        struct Ratio q=standard_rate(j);
        double rate=(double)q.num/q.den, err=fabs(avg/rate-1);
        if(err<avg_error) {avg_error=err; average=q;}
        if(known || best_error<=1e-9 || sum*rate<100000.0*11.5/12 ||
           m->frames[n].pts*rate<100000.0*n*0.8) continue;
        for(unsigned phase=0;phase<2;++phase) {
            double e_sum=0, e_squares=0;
            for(uint64_t i=1;i<=n;++i) {
                double pos=m->frames[i].pts*rate/100000.0+phase*0.5;
                double e=pos-nearest_even(pos);
                e_sum+=e; e_squares+=e*e;
            }
            double variance=e_squares/n-(e_sum/n)*(e_sum/n);
            if(variance<best_error && best_error>1e-9) {best_error=variance; best=q;}
        }
    }
    if((double)average.num/average.den<70 && (double)best.num/best.den>210) best=average;
    uint64_t div=gcd64(best.num,best.den); best.num/=div; best.den/=div;
    return best;
}

struct Sink {
    FILE *file;
    const struct Movie *movie;
    struct ApngPatch *patches;
    struct Ratio rate;
    uint64_t count, capacity, last_pts;
    bool raw;
};

static bool set_delay(struct ApngFrame *f,uint64_t num,uint64_t den) {
    return vive_apng_fraction(num,den,&f->delay_num,&f->delay_den);
}

static bool emit(struct Sink *s,uint64_t i,uint64_t pts) {
    const struct Movie *m=s->movie;
    const uint8_t *pixels=m->pixels+i*m->stride;
    if(s->raw) {
        ++s->count;
        return write_bytes(s->file,pixels,m->stride);
    }
    if(s->count==UINT32_MAX) return false;
    if(s->count==s->capacity) {
        uint64_t room=s->capacity ? s->capacity*2 : 16;
        if(room>SIZE_MAX/sizeof *s->patches) return false;
        struct ApngPatch *more=realloc(s->patches,room*sizeof *s->patches);
        if(!more) return false;
        s->patches=more; s->capacity=room;
    }
    if(s->count) {
        if(pts<=s->last_pts) pts=s->last_pts+1;
        uint64_t delta=pts-s->last_pts;
        if(delta>UINT64_MAX/s->rate.den || !set_delay(&s->patches[s->count-1].frame,delta*s->rate.den,s->rate.num)) return false;
    }
    s->last_pts=pts;
    struct ApngFrame frame={.width=m->w,.height=m->h};
    s->patches[s->count++]=(struct ApngPatch){pixels,m->stride,frame};
    return true;
}

static bool playback(const struct Options *o,struct Sink *sink) {
    const struct Movie *m=sink->movie;
    uint64_t plays=o->ignore_loop ? 1 : m->plays, next=0, previous=0, elapsed=0;
    struct ApngFrame last=m->frames[m->count-1];
    uint64_t span=last.pts+last.duration, prior_history[3]={0};
    unsigned sync=o->sync>=0 ? (unsigned)o->sync : sink->raw ? 0u : 1u;
    if(!sink->raw && !plays && o->limit==UINT64_MAX) return false;
    for(uint64_t play=0;(!plays || play<plays) && sink->count<o->limit;++play) {
        for(uint64_t i=0;i<m->count && sink->count<o->limit;++i) {
            const struct ApngFrame *f=m->frames+i;
            uint64_t count,prior,at;
            if(f->pts>UINT64_MAX-elapsed || !vive_apng_schedule(f->pts+elapsed,f->duration,next,sink->rate.num,
                                                                 sink->rate.den,sync,&count,&prior,&at)) return false;
            prior_history[2]=prior_history[1]; prior_history[1]=prior_history[0]; prior_history[0]=prior;
            for(uint64_t j=0;j<count && sink->count<o->limit;++j)
                if(!emit(sink,j<prior ? previous : i,at+j)) return false;
            next=at+count; previous=i;
        }
        if(span>UINT64_MAX-elapsed) return false;
        elapsed+=span;
    }
    uint64_t a=prior_history[0],b=prior_history[1],c=prior_history[2];
    uint64_t tail=a<b ? (b<c?b:a<c?c:a) : (a<c?a:b<c?c:b);
    for(uint64_t j=0;j<tail && sink->count<o->limit;++j) if(!emit(sink,previous,next+j)) return false;
    return true;
}

static bool end_chunk(FILE *file) {
    uint8_t end[12];
    uint64_t n;
    return vive_png_encode_chunk(end,sizeof end,0x49454e44,0,&n) && write_bytes(file,end,n) && fflush(file)==0;
}

static bool empty_apng(FILE *file) {
    static const uint8_t sig[]={137,80,78,71,13,10,26,10};
    return write_bytes(file,sig,sizeof sig) && end_chunk(file);
}

static bool remux(const struct Input *in,const struct Options *o,const struct Movie *m,FILE *out) {
    uint64_t skip=0;
    if(!o->copy_inkf) {
        for(;skip<m->count;++skip) {
            const struct ApngFrame *f=&m->frames[skip];
            if(f->width==m->w && f->height==m->h && (!f->blend || f->dispose==1 || (!skip && f->dispose==2))) break;
        }
    }
    uint64_t plays=o->ignore_loop ? 1 : m->plays;
    if(!o->limit || skip==m->count) return empty_apng(out);
    uint64_t wanted=o->limit;
    if(plays && plays<=(UINT64_MAX-skip)/m->count) {
        uint64_t available=plays*m->count-skip;
        if(available<wanted) wanted=available;
    }
    uint8_t *header=malloc(in->size);
    if(!header) return false;
    uint64_t first,header_len;
    bool ok=vive_apng_mux_header(in->base,in->size,header,in->size,wanted==1,&first,&header_len) &&
            write_bytes(out,header,header_len);
    free(header);
    uint64_t emitted=0;
    struct Ratio previous={0,1};
    for(uint64_t play=0;ok && (!plays || play<plays) && emitted<wanted;++play) {
        for(uint64_t i=play ? 0 : skip;ok && i<m->count && emitted<wanted;++i) {
            uint64_t at=m->offsets[i], next=m->offsets[i+1];
            const struct ApngFrame *f=&m->frames[i];
            struct Ratio delay={f->delay_num,f->delay_den};
            if(wanted>1 && !delay.num && !delay.den) {
                if(emitted+1<wanted) {
                    ok=vive_apng_fraction(m->frames[i].duration,100000,&delay.num,&delay.den);
                } else if(o->final_delay.num) {
                    ok=vive_apng_fraction(o->final_delay.num,o->final_delay.den,&delay.num,&delay.den);
                } else delay=previous;
                uint8_t control[38]; uint64_t bytes;
                ok=ok && vive_apng_mux_control(in->base,in->size,at,control,sizeof control,delay.num,delay.den,&bytes) &&
                   write_bytes(out,control,bytes);
            } else if(wanted>1) ok=write_bytes(out,in->base+at,38);
            previous=delay;
            ok=ok && write_bytes(out,in->base+at+38,next-at-38);
            ++emitted;
        }
    }
    return ok && end_chunk(out);
}

static bool finish(const struct Options *o,struct Sink *s) {
    if(s->raw) return fflush(s->file)==0;
    if(!s->count) return empty_apng(s->file);
    if(s->count==1) return png_output(s->file,s->patches[0].rgba,s->movie->stride,s->movie->w,s->movie->h,0x0806,o->pred,o->adam);
    struct ApngFrame *last=&s->patches[s->count-1].frame;
    if(o->final_delay.num) {
        if(!set_delay(last,o->final_delay.num,o->final_delay.den)) return false;
    } else {
        last->delay_num=s->patches[s->count-2].frame.delay_num;
        last->delay_den=s->patches[s->count-2].frame.delay_den;
    }
    return apng_encode(s->file,s->movie->w,s->movie->h,o->plays,s->patches,s->count,NULL,0,o->pred,o->adam);
}

int apng_command(int argc,char **argv) {
    struct Options o={.rate={25,1},.limit=UINT64_MAX,.plays=1,.default_fps=15,.pred=4,.sync=-1,.ignore_loop=true};
    if(!parse(&o,argc,argv)) {
        fputs("usage: vive-ffmpeg -f apng -i INPUT [-fps_mode passthrough] -pix_fmt rgba -f rawvideo OUTPUT\n"
              "       vive-ffmpeg -f rawvideo -pixel_format rgba -video_size WxH [-framerate N/D] -i INPUT [-plays N] [-final_delay N/D] -f apng OUTPUT\n",stderr);
        return 2;
    }
    struct Input in={.file=stdin_path(o.src) ? stdin : fopen(o.src,"rb")};
    if(!in.file) {perror(o.src); return 1;}
    struct Movie movie={0};
    bool raw_input=equal(o.from,"rawvideo"),raw_output=equal(o.to,"rawvideo");
    bool ok=map_input(&in) && (raw_input ? read_raw(&in,&o,&movie) : read_animation(&in,&o,&movie));
    bool incompatible_copy=ok && movie.static_png && equal(o.encoder,"copy");
    if(incompatible_copy) ok=false;
    struct Sink sink={.movie=&movie,.raw=raw_output};
    if(ok) {
        sink.rate=o.demux_time ? (struct Ratio){100000,1} : o.output_rate.num ? o.output_rate :
                  raw_input || movie.static_png ? o.rate : o.no_probe ? (struct Ratio){100000,1} : common_rate(&movie);
        if(raw_output) ok=convert(&movie,"rgba",o.output_fmt?o.output_fmt:movie.native);
        else ok=!o.output_fmt || equal(o.output_fmt,"rgba");
    }
    if(ok) {
        sink.file=open_output(in.file,equal(o.dst,"pipe:1") ? "-" : o.dst,o.overwrite);
        if(!sink.file) {perror(o.dst);ok=false;}
    }
    if(ok && equal(o.encoder,"copy")) ok=remux(&in,&o,&movie,sink.file);
    else if(ok) ok=playback(&o,&sink) && finish(&o,&sink);
    if(sink.file && fclose(sink.file)) ok=false;
    free(sink.patches); free(movie.offsets); free(movie.frames); free(movie.pixels);
    if(in.base) munmap((void *)in.base,in.size);
    if(in.file!=stdin) fclose(in.file);
    if(!ok) {
        fputs("invalid or unsupported APNG input, or media I/O failed\n",stderr);
        return incompatible_copy ? -EINVAL : 1;
    }
    /* The stock encoder flush returns EINVAL after writing an empty mux. */
    return !raw_output && !equal(o.encoder,"copy") && !sink.count ? -EINVAL : 0;
}
