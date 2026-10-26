/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "command.h"
#include "matroska.h"
#include "../media.h"
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

struct Args {
    const char *source, *dest;
    bool audio, data, overwrite;
    unsigned filter;
};

static bool arguments(int argc, char **argv, struct Args *out)
{
    const char *input_format = NULL, *output_format = NULL, *map = NULL, *codec = NULL;
    for (int i = 1; i < argc; i++) {
        const char *s = argv[i];
        if (!strcmp(s,"-y") || !strcmp(s,"-n")) out->overwrite = s[1] == 'y';
        else if (!strcmp(s,"-hide_banner") || !strcmp(s,"-nostdin") || !strcmp(s,"-nostats")) continue;
        else if ((!strcmp(s,"-v") || !strcmp(s,"-loglevel")) && i+1 < argc) {
            if (strcmp(argv[++i],"error")) return false;
        } else if (!strcmp(s,"-f") && i+1 < argc) {
            const char **target = out->source ? &output_format : &input_format;
            if (*target) return false;
            *target = argv[++i];
        } else if (!strcmp(s,"-i") && i+1 < argc && !out->source) out->source = argv[++i];
        else if (!strcmp(s,"-map") && i+1 < argc && out->source && !map) map = argv[++i];
        else if (!strcmp(s,"-bsf:v") && i+1 < argc && out->source && !out->filter) {
            const char *name = argv[++i];
            if (!strcmp(name,"dump_extra") || !strcmp(name,"dump_extra=freq=k") ||
                !strcmp(name,"dump_extra=freq=keyframe")) out->filter = 1;
            else if (!strcmp(name,"dump_extra=freq=e") || !strcmp(name,"dump_extra=freq=all")) out->filter = 2;
            else return false;
        }
        else if ((!strcmp(s,"-c") || !strcmp(s,"-c:a") || !strcmp(s,"-c:v"))
                 && i+1 < argc && out->source && !codec) {
            codec = s;
            if (strcmp(argv[++i],"copy")) return false;
        } else if (i+1 == argc && (*s != '-' || !strcmp(s,"-"))) out->dest = s;
        else return false;
    }
    if (!input_format || strcmp(input_format,"matroska") || !out->source ||
        !out->dest || !output_format || !map || !codec) return false;
    out->data = !strcmp(output_format,"data");
    if (!strcmp(map,"0:a:0") && strcmp(codec,"-c:v") && (out->data || !strcmp(output_format,"s16le")))
        out->audio = true;
    else if (strcmp(map,"0:v:0") || !strcmp(codec,"-c:a") || (!out->data && strcmp(output_format,"m4v")))
        return false;
    return !out->filter || (!out->audio && !out->data);
}

bool vive_matroska_copy_requested(int argc, char **argv)
{
    struct Args args = {0};
    return arguments(argc,argv,&args);
}

struct Output {
    const uint8_t *metadata;
    size_t metadata_bytes;
    FILE *sink;
    bool audio, data, flush;
    uint64_t track, codec, private_at, private_len, started;
    unsigned filter;
};

static bool select_output(void *ctx, const uint8_t *src, size_t bytes, const uint64_t h[7],
                          const uint64_t selected[2])
{
    (void)h;
    struct Output *o=ctx;
    o->metadata=src; o->metadata_bytes=bytes;
    o->track=selected[o->audio];
    return o->track!=0;
}

static bool select_codec(void *ctx, const uint64_t t[18])
{
    struct Output *o = ctx;
    if (t[1] != o->track) return true;
    o->codec=t[9]; o->private_at=t[5]; o->private_len=t[6];
    if (!o->data && o->codec != (o->audio ? VIVE_MKV_PCM_S16LE : VIVE_MKV_MPEG4)) return false;
    return true;
}

static bool copy_frame(void *ctx, const uint8_t *payload, size_t size, const uint64_t b[12],
                       const uint64_t frame[8])
{
    (void)frame;
    struct Output *o=ctx;
    if (b[3]!=o->track) return true;
    uint64_t emit, prefix=0;
    if (o->codec==VIVE_MKV_MPEG4) {
        if (!vive_mkv_m4v_views(payload,size,o->metadata,o->metadata_bytes,0,size,
                                o->private_at,o->private_len,b[5],o->started,o->filter,&emit,&prefix)) return false;
    } else if (!vive_mkv_data_views(payload,size,o->metadata,o->metadata_bytes,0,size,
                                    o->private_at,o->private_len,b[5],o->started,o->codec,&emit)) return false;
    if (!emit) return true;
    o->started=1;
    if (prefix && !write_bytes(o->sink,o->metadata+o->private_at,(size_t)prefix)) return false;
    return write_bytes(o->sink,payload,size) && (!o->flush || !fflush(o->sink));
}

int vive_matroska_copy_command(int argc, char **argv)
{
    struct Args a = {0};
    if (!arguments(argc,argv,&a)) return 2;
    const bool input_pipe = !strcmp(a.source,"-") || !strcmp(a.source,"pipe:0");
    FILE *source = input_pipe ? stdin : fopen(a.source,"rb");
    FILE *staged = NULL, *dest = NULL;
    struct Input in = {0};
    bool ok = false;
    if (!source) { perror(a.source); return 1; }

    struct stat st;
    if (fstat(fileno(source),&st)) goto done;
    const bool streaming=!S_ISREG(st.st_mode);
    bool live=streaming && (!strcmp(a.dest,"-") || !strcmp(a.dest,"pipe:1"));
    if (live) {
        dest=open_output(source,"-",a.overwrite);
        if (!dest) { perror(a.dest); goto done; }
    } else if (!(staged=tmpfile())) goto done;
    struct Output output={.sink=live ? dest : staged,.audio=a.audio,.data=a.data,.filter=a.filter,.flush=live};
    const struct ViveMkvBorrowVisitor visitor={select_output,select_codec,copy_frame};
    const char *error;
    if (streaming) error=vive_mkv_visit_stream(source,false,&visitor,&output);
    else {
        int fd=dup(fileno(source));
        if (fd<0) goto done;
        in.file=fdopen(fd,"rb");
        if (!in.file) { close(fd); goto done; }
        off_t offset=ftello(in.file);
        if (offset<0 || !map_input(&in)) goto done;
        size_t skip=(uintmax_t)offset<in.size ? (size_t)offset : in.size;
        error=vive_mkv_visit_borrowed(in.base ? in.base+skip : NULL,in.size-skip,false,&visitor,&output);
    }
    if (error) { fprintf(stderr,"Matroska %s refused\n",error); goto done; }
    if (live) { ok=fflush(dest)==0; goto done; }
    if (fseek(staged,0,SEEK_SET)) goto done;
    dest = open_output(source,!strcmp(a.dest,"pipe:1") ? "-" : a.dest,a.overwrite);
    if (!dest) { perror(a.dest); goto done; }
    unsigned char buf[65536];
    size_t n;
    while ((n=fread(buf,1,sizeof(buf),staged)) != 0)
        if (!write_bytes(dest,buf,n)) goto done;
    ok = !ferror(staged) && fflush(dest) == 0;
done:
    if (dest && dest != stdout && fclose(dest)) ok = false;
    if (staged) fclose(staged);
    if (in.base) munmap((void *)in.base,in.size);
    if (in.file) fclose(in.file);
    if (source != stdin) fclose(source);
    return ok ? 0 : 1;
}
