/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "avi.h"
#include "../media.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

static bool ends_avi(const char *name)
{
    const char *suffix=strrchr(name,'.');
    return suffix && !strcmp(suffix,".avi");
}

bool vive_avi_requested(int argc, char **argv)
{
    for (int i=1;i+1<argc;++i)
        if ((!strcmp(argv[i],"-f") && !strcmp(argv[i+1],"avi")) ||
            (!strcmp(argv[i],"-i") && ends_avi(argv[i+1]))) return true;
    return argc>1 && ends_avi(argv[argc-1]);
}

struct Output { FILE *dest; int kind,depth; unsigned stream; };

static bool select_stream(void *ctx,const struct AviFile *m)
{
    struct Output *out=ctx;
    for (unsigned i=0;i<m->streams;++i) if (m->track[i].kind==(unsigned)out->kind &&
        (!out->depth || m->track[i].depth==(unsigned)out->depth)) { out->stream=i; return true; }
    return false;
}

static bool copy_packet(void *ctx,const struct AviFile *m,const struct AviPacket *p,const uint8_t *bytes)
{
    (void)m;
    struct Output *out=ctx;
    return p->stream!=out->stream ||
        (fwrite(bytes,1,(size_t)p->size,out->dest)==p->size && (out->dest!=stdout || !fflush(out->dest)));
}

static bool input_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:0"); }
static bool output_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:1"); }

int vive_avi_command(int argc,char **argv)
{
    const char *src=NULL,*dst=NULL,*infmt=NULL,*outfmt=NULL,*map=NULL;
    bool copy=false,overwrite=false;
    uint64_t segment=0;
    uint32_t padding=1016;
    for (int i=1;i<argc;++i) {
        const char *s=argv[i];
        if (!strcmp(s,"-y") || !strcmp(s,"-n")) overwrite=s[1]=='y';
        else if (!strcmp(s,"-hide_banner") || !strcmp(s,"-nostdin") || !strcmp(s,"-nostats")) continue;
        else if (!strcmp(s,"-v") && i+1<argc && !strcmp(argv[i+1],"error")) ++i;
        else if (!strcmp(s,"-i") && i+1<argc && !src) src=argv[++i];
        else if (!strcmp(s,"-f") && i+1<argc) { if (src) outfmt=argv[++i]; else infmt=argv[++i]; }
        else if (!strcmp(s,"-c") && i+1<argc && !strcmp(argv[i+1],"copy")) { copy=true; ++i; }
        else if (!strcmp(s,"-map") && i+1<argc && !map) map=argv[++i];
        else if (!strcmp(s,"-metadata_header_padding") && i+1<argc) {
            const char *v=argv[++i]; char *end; errno=0;
            long n=strtol(v,&end,10);
            if (!*v || *end || errno || n < -1 || n>INT32_MAX) return 2;
            padding=n<0 ? 1016 : (uint32_t)n;
        }
        else if (!strcmp(s,"-avi_segment_bytes") && i+1<argc) {
            char *end; const char *v=argv[++i]; errno=0;
            segment=strtoull(v,&end,10);
            if (errno || *v<'0' || *v>'9' || *end || segment<4096 || segment>0x40000000) return 2;
        } else if (src && !dst && (s[0]!='-' || !strcmp(s,"-"))) dst=s;
        else return 2;
    }
    if (!src || !dst || !copy || (infmt ? strcmp(infmt,"avi")!=0 : !ends_avi(src))) return 2;
    if (!outfmt && ends_avi(dst)) outfmt="avi";
    if (!outfmt) return 2;
    bool mux=!strcmp(outfmt,"avi");
    struct Output selected={0};
    if (mux) {
        if (map && strcmp(map,"0")) return 2;
    } else {
        if (!map || (strcmp(map,"0:v:0") && strcmp(map,"0:a:0"))) return 2;
        selected.kind=map[2]=='v' ? AVI_VIDEO : AVI_AUDIO;
        if (strcmp(outfmt,"data")) {
            if (selected.kind!=AVI_AUDIO) return 2;
            if (!strcmp(outfmt,"s16le")) selected.depth=16;
            else if (!strcmp(outfmt,"s24le")) selected.depth=24;
            else if (!strcmp(outfmt,"s32le")) selected.depth=32;
            else if (!strcmp(outfmt,"u8")) selected.depth=8;
            else return 2;
        }
    }
    FILE *input=input_pipe(src) ? stdin : fopen(src,"rb");
    if (!input) { perror(src); return 1; }
    bool standard=output_pipe(dst);
    FILE *out=open_output(input,standard ? "-" : dst,overwrite);
    const char *error=out ? NULL : "cannot open output";
    struct AviFile movie={0};
    struct AviWriter *w=NULL;
    if (!error && mux) {
        w=avi_writer_new(out,!standard && ftello(out)>=0,segment,padding);
        if (!w) error="cannot allocate AVI writer";
        else if (!input_pipe(src) && ftello(input)>=0) {
            struct AviFile index={0};
            error=avi_load_index(input,&index);
            if (!error && (!avi_writer_index(w,&index) || fseeko(input,0,SEEK_SET))) error="cannot use AVI rate index";
            avi_clear(&index);
        }
        if (!error) error=avi_read(input,&movie,avi_writer_begin,avi_writer_packet,w);
        if (!error && !avi_writer_end(w)) error="cannot write AVI trailer";
    } else if (!error) {
        selected.dest=out;
        error=avi_read(input,&movie,select_stream,copy_packet,&selected);
    }
    avi_writer_free(w); avi_clear(&movie);
    if (input!=stdin && fclose(input) && !error) error="cannot close input";
    if (out && (standard ? fflush(out) : fclose(out)) && !error) error="cannot close output";
    if (error) fprintf(stderr,"vive-ffmpeg: AVI: %s\n",error);
    return error!=NULL;
}
