/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "aiff.h"
#include "../media.h"
#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static const char *const formats[]={"","s8","s16be","s24be","s32be","s16le","u8","f32be","f64be"};
static const char *const text_keys[]={"title","author","copyright","comment"};

static bool source_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:0"); }
static bool dest_pipe(const char *s) { return !strcmp(s,"-") || !strcmp(s,"pipe:1"); }

static unsigned raw_codec(const char *name)
{
    for (unsigned i=1; i<sizeof formats/sizeof formats[0]; ++i)
        if (!strcmp(formats[i],name)) return i;
    return 0;
}

static bool aiff_name(const char *path)
{
    const char *ext=strrchr(path,'.');
    return ext && (!strcmp(ext,".aiff") || !strcmp(ext,".aif") || !strcmp(ext,".aifc") || !strcmp(ext,".afc"));
}

bool vive_aiff_requested(int argc, char **argv)
{
    for (int i=1;i<argc;++i) {
        if (!strcmp(argv[i],"-f") && i+1<argc && !strcmp(argv[i+1],"aiff")) return true;
        if (!strcmp(argv[i],"-i") && i+1<argc && aiff_name(argv[i+1])) return true;
    }
    return argc>1 && aiff_name(argv[argc-1]);
}

struct Options {
    const char *src,*dest,*in,*out,*text[4];
    uint64_t rate,channels;
    bool overwrite,finite,copy;
};

static bool integer(const char *s, uint64_t *out)
{
    char *end;
    errno=0;
    unsigned long long n=strtoull(s,&end,10);
    if (*s<'0' || *s>'9' || *end || errno) return false;
    *out=n;
    return true;
}

static bool options(int argc, char **argv, struct Options *a)
{
    a->rate=44100; a->channels=1;
    for (int i=1;i<argc;++i) {
        const char *s=argv[i];
        if (!strcmp(s,"-y") || !strcmp(s,"-n")) a->overwrite=s[1]=='y';
        else if (!strcmp(s,"-hide_banner") || !strcmp(s,"-nostdin") || !strcmp(s,"-nostats")) continue;
        else if ((!strcmp(s,"-v") || !strcmp(s,"-loglevel")) && i+1<argc && !strcmp(argv[i+1],"error")) ++i;
        else if (!strcmp(s,"-f") && i+1<argc) {
            const char **slot=a->src ? &a->out : &a->in;
            if (*slot) return false;
            *slot=argv[++i];
        } else if (!strcmp(s,"-i") && i+1<argc && !a->src) a->src=argv[++i];
        else if ((!strcmp(s,"-ar") || !strcmp(s,"-ac")) && i+1<argc && !a->src) {
            if (!integer(argv[++i],s[2]=='r' ? &a->rate : &a->channels)) return false;
        } else if (!strcmp(s,"-aiff_finite") && i+1<argc && !strcmp(argv[i+1],"1")) { ++i; a->finite=true; }
        else if ((!strcmp(s,"-c") || !strcmp(s,"-c:a") || !strcmp(s,"-acodec")) && i+1<argc && !strcmp(argv[i+1],"copy")) { ++i; a->copy=true; }
        else if (!strcmp(s,"-map") && i+1<argc && (!strcmp(argv[i+1],"0:a:0") || !strcmp(argv[i+1],"0:0"))) ++i;
        else if (!strcmp(s,"-metadata") && i+1<argc) {
            const char *kv=argv[++i],*eq=strchr(kv,'=');
            if (!eq) return false;
            unsigned k=0;
            for (;k<4;++k) if ((size_t)(eq-kv)==strlen(text_keys[k]) && !strncmp(kv,text_keys[k],(size_t)(eq-kv))) break;
            if (k==4) return false;
            a->text[k]=eq+1;
        } else if (a->src && !a->dest && (s[0]!='-' || !strcmp(s,"-"))) a->dest=s;
        else return false;
    }
    if (!a->src || !a->dest || !a->copy) return false;
    if (!a->in && aiff_name(a->src)) a->in="aiff";
    if (!a->out && aiff_name(a->dest)) a->out="aiff";
    return a->in && a->out;
}

struct Copy { FILE *file; unsigned codec; };
static bool copy_packet(void *ctx, const struct AiffInfo *s, const uint8_t *data, size_t n,
                        uint64_t pos, uint64_t pts, uint64_t duration)
{
    struct Copy *sink=ctx;
    (void)pos; (void)pts; (void)duration;
    return (!sink->codec || sink->codec==s->codec) && fwrite(data,1,n,sink->file)==n &&
           (sink->file!=stdout || !fflush(sink->file));
}

int vive_aiff_command(int argc, char **argv)
{
    struct Options a={0};
    if (!options(argc,argv,&a)) return 2;
    bool demux=!strcmp(a.in,"aiff"), mux=!strcmp(a.out,"aiff");
    unsigned raw=raw_codec(demux ? a.out : a.in);
    if ((!demux && !mux) || (a.finite && !mux)) return 2;
    if ((!demux || !mux) && !raw && !(demux && !strcmp(a.out,"data"))) return 2;
    FILE *src=source_pipe(a.src) ? stdin : fopen(a.src,"rb");
    if (!src) { perror("AIFF input"); return 1; }
    bool pipe=dest_pipe(a.dest);
    FILE *dest=open_output(src,pipe ? "-" : a.dest,a.overwrite);
    FILE *spool=NULL;
    struct AiffInfo info={0};
    const char *error=dest ? NULL : "cannot open output";
    bool nonseekable=pipe || (dest && ftello(dest)<0);
    enum AiffMode mode=nonseekable ? (a.finite ? AIFF_FINITE_PIPE : AIFF_STOCK_PIPE) : AIFF_SEEKABLE;
    if (!error && demux) {
        if (mux && !(spool=tmpfile())) error="cannot create remux spool";
        struct Copy sink={spool ? spool : dest,raw};
        if (!error) error=aiff_demux(src,&info,copy_packet,&sink);
        if (!error && raw && raw!=info.codec) error="raw output format differs from source PCM";
        if (!error && spool && fseeko(spool,0,SEEK_SET)) error="cannot rewind remux payload";
    }
    if (!error && mux) {
        for (unsigned i=0;i<4;++i) if (!a.text[i]) a.text[i]=info.text[i];
        error=aiff_mux(spool ? spool : src,dest,mode,demux ? info.codec : raw,demux ? info.channels : a.channels,
                       demux ? info.rate : a.rate,demux ? info.tag : 0,info.layout_channels,a.text);
    }
    if (spool) fclose(spool);
    aiff_clear(&info);
    if (src!=stdin && fclose(src) && !error) error="cannot close input";
    if (dest && (pipe ? fflush(dest) : fclose(dest)) && !error) error="cannot close output";
    if (error) fprintf(stderr,"vive-ffmpeg: AIFF: %s\n",error);
    return error!=NULL;
}
