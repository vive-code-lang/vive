/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include "../fftools/argv.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

static void usage(FILE *out)
{
    fputs("vive-ffprobe [-show_format] [-show_streams] [-show_packets] [-show_chapters] [-show_error] [-show_entries sections]\n"
          "             [-select_streams stream] [-count_packets] [-show_data] [-of default|json|compact|csv|flat|ini|xml] input\n",out);
}
extern bool vive_probe_options(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,
                               uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_probe_entry_list(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);

static char *parse(struct Options *o,int argc,char **argv)
{
    struct FFViveArgs packed;
    if (!ff_vive_pack_args(argc,argv,&packed)) return NULL;
    size_t room=packed.size+N_SECTIONS+4;
    char *args=realloc(packed.data,packed.size+room);
    if (!args) { free(packed.data); return NULL; }
    uint8_t *groups=calloc(packed.size ? packed.size : 1,1);
    uint64_t path,features,writer,escape,separator,flags,optional;
    if (!groups || !vive_probe_options((const uint8_t *)args,packed.size,groups,packed.size,&path,&features,
                                      &writer,&escape,&separator,&flags,&optional,&o->selector_kind,&o->selector_ordinal)) {
        free(groups); free(args); return NULL;
    }
    o->path=args+path;
    o->writer=writer; o->escape=escape; o->separator=(char)separator;
    o->optional=(int)(int64_t)optional;
    o->writer_flags=flags;
    o->show_entries=features&1; o->count=features&2; o->data=features&4; o->pipe=features&8;
    const char **lists[]={&o->entries[PACKET],&o->entries[STREAM],&o->entries[CHAPTER],&o->entries[FORMAT],
                          &o->entries[ERROR_SECTION],&o->tag_entries[0],&o->tag_entries[1],&o->disposition_entries,&o->tag_entries[2]};
    size_t at=0;
    for (size_t i=0;i<N_SECTIONS+4;i++) {
        char *names=args+packed.size+at;
        uint64_t policy,length;
        if (!vive_probe_entry_list((const uint8_t *)args,packed.size,groups,packed.size,(uint8_t *)names,room-at,
                                   i,&policy,&length)) { free(groups); free(args); return NULL; }
        bool enabled=policy==1 || length;
        if (i<N_SECTIONS) o->section[i]=enabled; else o->extra[i-N_SECTIONS]=enabled;
        if (policy==2) { names[length]=0; *lists[i]=names; at+=length+1; }
    }
    free(groups);
    return args;
}
static uint8_t *read_all(FILE *file,size_t *size)
{
    size_t n=0,cap=32768; uint8_t *buf=malloc(cap);
    if (!buf) return NULL;
    for (;;) {
        size_t got=fread(buf+n,1,cap-n,file); n+=got;
        if (n<cap) break;
        if (cap>SIZE_MAX/2) { free(buf); errno=ENOMEM; return NULL; }
        cap*=2;
        uint8_t *next=realloc(buf,cap); if (!next) { free(buf); return NULL; }
        buf=next;
    }
    if (ferror(file)) { free(buf); return NULL; }
    *size=n; return buf;
}
int main(int argc,char **argv)
{
    struct Options o={0};
    if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"-help"))) { usage(stdout); return 0; }
    char *args=parse(&o,argc,argv);
    if (!args) { usage(stderr); return 1; }
    FILE *f=o.pipe ? stdin : fopen(o.path,"rb");
    struct Probe p={.pipe=o.pipe,.want_chapters=o.section[CHAPTER] || o.extra[3]}; uint8_t *bytes=NULL; const char *detail=NULL; int code=0;
    if (!f) { code=-errno; detail="cannot open input"; }
    else {
        errno=0; bytes=read_all(f,&p.size);
        if (!bytes) { code=-(errno ? errno : EIO); detail="cannot read input"; }
        if (!o.pipe) fclose(f);
        if (bytes) {
            p.bytes=bytes; errno=0; detail=probe_media(&p);
            if (detail) code=p.error_code ? p.error_code : errno==ENOMEM ? -ENOMEM : -1094995529; /* AVERROR_INVALIDDATA */
        }
    }
    bool ok;
    if (code) {
        const char *message=code==-1094995529 ? "Invalid data found when processing input" : strerror(-code);
        fprintf(stderr,"%s: %s\n",o.path,detail); probe_write_error(stdout,&o,code,message); ok=false;
    } else ok=probe_write(stdout,&p,&o) && !fflush(stdout);
    for (size_t i=0;i<p.stream_count;i++) free(p.streams[i].tags.items);
    for (size_t i=0;i<p.chapter_count;i++) free(p.chapters[i].tags.items);
    free(p.chapters); free(p.tags.items); free(p.packets); free(bytes); free(args);
    return !ok;
}
