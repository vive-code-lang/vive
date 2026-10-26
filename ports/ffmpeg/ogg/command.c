/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "command.h"
#include "stream.h"
#include "../media.h"
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

struct Source { const char *path, *format; FILE *file; };
struct Map { size_t source; enum OggMap mode; uint64_t index; };
struct Options {
    struct Source *inputs;
    struct Map *maps;
    size_t count, mapped;
    const char *destination, *format, *codec;
    bool overwrite, bitexact;
    uint64_t serial, duration;
};

static bool ogg(const char *s) { return !strcmp(s,"ogg") || !strcmp(s,"oga"); }
static const char *suffix(const char *s) {
    const char *dot=strrchr(s,'.');
    return dot ? dot+1 : "";
}
static bool input_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:0"); }
static bool output_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:1"); }

bool vive_ogg_requested(int argc,char **argv) {
    for (int i=1;i+1<argc;i++) {
        if (!strcmp(argv[i],"-f") && ogg(argv[i+1])) return true;
        if (!strcmp(argv[i],"-i") && ogg(suffix(argv[i+1]))) return true;
    }
    return argc>1 && ogg(suffix(argv[argc-1]));
}

static bool number(const char *s,char **end,uint64_t *v) {
    if (*s<'0' || *s>'9') return false;
    errno=0;
    *v=strtoull(s,end,10);
    return !errno;
}

static bool parse_map(const char *s,struct Map *m) {
    char *end;
    uint64_t input;
    if (!number(s,&end,&input) || *end!=':' || input>SIZE_MAX) return false;
    s=end+1;
    m->source=(size_t)input;
    m->mode=OGG_STREAM_INDEX;
    if (s[0]=='a' && s[1]==':') { m->mode=OGG_AUDIO_INDEX; s+=2; }
    return number(s,&end,&m->index) && !*end;
}

static bool options(int argc,char **argv,struct Options *o) {
    const char *format=NULL;
    bool stdin_used=false;
    o->duration=1000000;
    for (int i=1;i<argc;i++) {
        const char *s=argv[i];
        if (!strcmp(s,"-y") || !strcmp(s,"-n")) o->overwrite=s[1]=='y';
        else if (!strcmp(s,"-bitexact")) o->bitexact=true;
        else if (!strcmp(s,"-hide_banner") || !strcmp(s,"-nostdin") || !strcmp(s,"-nostats")) continue;
        else if ((!strcmp(s,"-v") || !strcmp(s,"-loglevel")) && i+1<argc && !strcmp(argv[i+1],"error")) ++i;
        else if (!strcmp(s,"-f") && i+1<argc && !format) format=argv[++i];
        else if (!strcmp(s,"-i") && i+1<argc && !o->destination) {
            const char *path=argv[++i];
            if (input_pipe(path)) {
                if (stdin_used) return false;
                stdin_used=true;
            }
            o->inputs[o->count++]=(struct Source){path,format ? format : suffix(path),NULL};
            format=NULL;
        } else if (!strcmp(s,"-map") && i+1<argc && !o->destination) {
            if (!parse_map(argv[++i],&o->maps[o->mapped])) return false;
            ++o->mapped;
        } else if ((!strcmp(s,"-c") || !strcmp(s,"-c:a") || !strcmp(s,"-codec:a") || !strcmp(s,"-acodec"))
                   && i+1<argc && o->count) o->codec=argv[++i];
        else if ((!strcmp(s,"-serial_offset") || !strcmp(s,"-page_duration")) && i+1<argc) {
            char *end; uint64_t v;
            if (!number(argv[++i],&end,&v) || *end) return false;
            if (!strcmp(s,"-serial_offset")) {
                if (v>INT_MAX) return false;
                o->serial=v;
            } else {
                if (v>INT64_MAX) return false;
                o->duration=v;
            }
        } else if (o->count && !o->destination && (s[0]!='-' || !strcmp(s,"-"))) {
            o->destination=s; o->format=format ? format : suffix(s); format=NULL;
        } else return false;
    }
    if (!o->count || !o->destination || format) return false;
    for (size_t i=0;i<o->mapped;i++) if (o->maps[i].source>=o->count) return false;
    if (!o->mapped) {
        if (o->count!=1) return false;
        o->maps[o->mapped++]=(struct Map){0,OGG_AUTO_AUDIO,0};
    }
    return true;
}

static unsigned pcm_format(const char *s) {
    static const struct { const char *name; unsigned format; } pcm[]={
        {"s16le",PCM},{"s24le",S24LE},{"s24be",S24BE},{"s32le",S32LE},{"u8",U8},{"alaw",ALAW},{"mulaw",MULAW}};
    for (size_t i=0;i<sizeof pcm/sizeof *pcm;i++) if (!strcmp(s,pcm[i].name)) return pcm[i].format;
    return 0;
}

/* Admit the descriptor against every input before a named file is truncated.
   A path lookup here would miss aliases and could race with rename. */
static FILE *destination(const struct Options *o) {
    const char *path=output_pipe(o->destination) ? "-" : o->destination;
    if (o->count==1) return open_output(o->inputs[0].file,path,o->overwrite);
    bool standard=!strcmp(path,"-");
    int fd=standard ? fileno(stdout) : open(path,O_WRONLY|O_CREAT|(o->overwrite ? 0 : O_EXCL),0666);
    if (fd<0) return NULL;
    struct stat to,src;
    if (fstat(fd,&to)) goto failed;
    for (size_t i=0;i<o->count;i++) {
        if (fstat(fileno(o->inputs[i].file),&src)) goto failed;
        if ((!standard || S_ISREG(src.st_mode)) && src.st_dev==to.st_dev && src.st_ino==to.st_ino) goto failed;
    }
    if (standard) return stdout;
    if (o->overwrite && S_ISREG(to.st_mode) && ftruncate(fd,0)) goto failed;
    FILE *out=fdopen(fd,"wb");
    if (out) return out;
failed:
    if (!standard) close(fd);
    return NULL;
}

struct Pcm { FILE *out; unsigned from,to; };
static bool write_pcm(void *opaque,const uint8_t *data,size_t n) {
    struct Pcm *p=opaque;
    return audio_block(p->out,p->from,p->to,data,n) && !fflush(p->out);
}
static bool write_frame(void *opaque,uint32_t serial,uint64_t pts,uint64_t duration,uint64_t granule,
                        const uint8_t *data,size_t n) {
    (void)serial; (void)pts; (void)duration; (void)granule;
    FILE *file=opaque;
    return fwrite(data,1,n,file)==n && !fflush(file);
}

static const char *admit(struct Source *source,const struct Map *map,struct OggReader **r,
                         struct OggSelected *selected) {
    switch (ogg_flac_open(source->file,map->mode,map->index,false,r,selected)) {
    case OGG_ADMITTED: return NULL;
    case OGG_MISSING_STREAM: return "requested Ogg stream was not found";
    case OGG_UNSUPPORTED_STREAM: return "selected Ogg stream uses an unsupported codec";
    default: return "invalid Ogg input";
    }
}

static const char *demux(const struct Options *o,FILE **out) {
    if (o->mapped!=1) return "one stream map is required for this output";
    const struct Map *map=o->maps;
    if (!ogg(o->inputs[map->source].format)) return "input must be Ogg";
    unsigned raw=pcm_format(o->format);
    bool copy=o->codec && !strcmp(o->codec,"copy"), native=!strcmp(o->format,"flac"), data=!strcmp(o->format,"data");
    if (native || data) {
        if (!copy) return "FLAC and data outputs require stream copy";
    } else if (!raw || (o->codec && (strncmp(o->codec,"pcm_",4) || pcm_format(o->codec+4)!=raw)))
        return "unsupported Ogg output format or codec";
    struct OggReader *r=NULL;
    struct OggSelected selection;
    const char *error=admit(&o->inputs[map->source],map,&r,&selection);
    if (error) return error;
    if (!(*out=destination(o))) error="cannot open output";
    else {
        struct Pcm pcm={*out,selection.bits<=16 ? PCM : S32LE,raw};
        bool ok=raw ? ogg_flac_read(r,NULL,OGG_PCM,NULL,write_pcm,&pcm) :
                ogg_flac_read(r,native ? *out : NULL,OGG_NATIVE_FLAC,data ? write_frame : NULL,NULL,*out);
        if (!ok) error="invalid Ogg stream or output error";
    }
    ogg_flac_close(r);
    return error;
}

static const char *mux(const struct Options *o,FILE **out) {
    if (!o->codec || strcmp(o->codec,"copy")) return "Ogg output requires FLAC stream copy";
    FILE **tracks=calloc(o->mapped,sizeof *tracks), **spools=calloc(o->mapped,sizeof *spools);
    const char *error=(!tracks || !spools) ? "cannot allocate stream list" : NULL;
    for (size_t i=0;!error && i<o->mapped;i++) {
        const struct Map *m=&o->maps[i];
        struct Source *s=&o->inputs[m->source];
        for (size_t j=0;j<i;j++) if (o->maps[j].source==m->source) error="each mux stream needs a separate input";
        if (error) break;
        if (!strcmp(s->format,"flac")) {
            if (m->index) error="requested native FLAC stream was not found";
            else tracks[i]=s->file;
        } else if (ogg(s->format)) {
            struct OggReader *r=NULL; struct OggSelected selected;
            error=admit(s,m,&r,&selected);
            if (!error) {
                tracks[i]=spools[i]=tmpfile();
                if (!tracks[i] || !ogg_flac_read(r,tracks[i],OGG_NATIVE_FLAC,NULL,NULL,NULL) ||
                    fseeko(tracks[i],0,SEEK_SET)) error="cannot spool selected Ogg stream";
                ogg_flac_close(r);
            }
        } else error="Ogg mux accepts native FLAC or a selected FLAC stream from Ogg";
    }
    if (!error && !(*out=destination(o))) error="cannot open output";
    if (!error && !ogg_flac_mux_command(tracks,o->mapped,*out,(uint32_t)o->serial,o->duration,o->bitexact))
        error="invalid FLAC stream or Ogg output error";
    if (spools) for (size_t i=0;i<o->mapped;i++) if (spools[i]) fclose(spools[i]);
    free(spools); free(tracks);
    return error;
}

int vive_ogg_command(int argc,char **argv) {
    struct Options o={0};
    o.inputs=calloc((size_t)argc,sizeof *o.inputs);
    o.maps=calloc((size_t)argc,sizeof *o.maps);
    const char *error=NULL;
    int status=1;
    FILE *out=NULL;
    if (!o.inputs || !o.maps) error="cannot allocate input list";
    else if (!options(argc,argv,&o)) { error="unsupported options or stream map"; status=2; }
    for (size_t i=0;!error && i<o.count;i++) {
        struct Source *s=&o.inputs[i];
        s->file=input_pipe(s->path) ? stdin : fopen(s->path,"rb");
        if (!s->file) error="cannot open input";
    }
    if (!error) error=ogg(o.format) ? mux(&o,&out) : demux(&o,&out);
    if (out && (out==stdout ? fflush(out) : fclose(out)) && !error) error="cannot close output";
    for (size_t i=0;i<o.count;i++) if (o.inputs[i].file && o.inputs[i].file!=stdin) fclose(o.inputs[i].file);
    free(o.maps); free(o.inputs);
    if (error) fprintf(stderr,"vive-ffmpeg: Ogg: %s\n",error);
    return error ? status : 0;
}
