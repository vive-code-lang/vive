/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "probe.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

static void usage(FILE *out)
{
    fputs("vive-ffprobe [-show_format] [-show_streams] [-show_packets] [-show_chapters] [-show_error] [-show_entries sections]\n"
          "             [-select_streams stream] [-count_packets] [-show_data] [-of default|json|compact|csv|flat|ini] input\n",out);
}
static bool entries(struct Options *o,char *list)
{
    o->show_entries=true;
    for (char *group=list; group;) {
        char *next=strchr(group,':'); if (next) *next++=0;
        char *fields=strchr(group,'='); if (fields) *fields++=0;
        enum Section sec;
        if (!strcmp(group,"packet")) sec=PACKET;
        else if (!strcmp(group,"stream")) sec=STREAM;
        else if (!strcmp(group,"format")) sec=FORMAT;
        else if (!strcmp(group,"error")) sec=ERROR_SECTION;
        else if (!strcmp(group,"chapter")) sec=CHAPTER;
        else if (!strcmp(group,"stream_tags") || !strcmp(group,"format_tags") || !strcmp(group,"stream_disposition") || !strcmp(group,"chapter_tags")) {
            size_t sub=!strcmp(group,"stream_tags") ? 0 : !strcmp(group,"format_tags") ? 1 : !strcmp(group,"stream_disposition") ? 2 : 3;
            if (sub==2) o->disposition_entries=fields; else o->tag_entries[sub==3 ? 2 : sub]=fields;
            o->extra[sub]=!fields || *fields;
            group=next; continue;
        } else return false;
        o->section[sec]=!fields || *fields; o->entries[sec]=fields;
        group=next;
    }
    return true;
}
static bool numeric(const char *s)
{ return *s && strspn(s,"0123456789")==strlen(s); }
static bool onoff(const char *value,bool *out)
{
    if (!strcmp(value,"0")) *out=false;
    else if (!strcmp(value,"1")) *out=true;
    else return false;
    return true;
}
static bool writer(struct Options *o,char *spec)
{
    char *list=strchr(spec,'='); if (list) *list++=0;
    o->no_keys=o->no_wrappers=false; o->print_section=true;
    if (!strcmp(spec,"json")) {
        o->writer=JSON_WRITER;
        return !list || !strcmp(list,"compact=1") || !strcmp(list,"compact=0");
    }
    o->hierarchical=true;
    if (!strcmp(spec,"default")) o->writer=DEFAULT_WRITER;
    else if (!strcmp(spec,"flat")) { o->writer=FLAT_WRITER; o->separator='.'; }
    else if (!strcmp(spec,"ini")) { o->writer=INI_WRITER; o->separator='.'; }
    else if (!strcmp(spec,"compact") || !strcmp(spec,"csv")) {
        bool csv=!strcmp(spec,"csv"); o->writer=COMPACT_WRITER;
        o->escape=csv ? CSV_ESCAPE : C_ESCAPE; o->separator=csv ? ',' : '|'; o->no_keys=csv;
    } else return false;
    while (list) {
        char *next=strchr(list,':'); if (next) *next++=0;
        char *v=strchr(list,'='); if (!v) return false; *v++=0;
        if (o->writer==INI_WRITER || o->writer==FLAT_WRITER) {
            if (!strcmp(list,"h") || !strcmp(list,"hierarchical")) { if (!onoff(v,&o->hierarchical)) return false; }
            else if (o->writer==FLAT_WRITER && (!strcmp(list,"s") || !strcmp(list,"sep_char")) && *v && !v[1]) o->separator=*v;
            else return false;
        } else if (!strcmp(list,"nk") || !strcmp(list,"nokey")) { if (!onoff(v,&o->no_keys)) return false; }
        else if (o->writer==DEFAULT_WRITER && (!strcmp(list,"nw") || !strcmp(list,"noprint_wrappers"))) {
            if (!onoff(v,&o->no_wrappers)) return false;
        } else if (o->writer==COMPACT_WRITER && (!strcmp(list,"p") || !strcmp(list,"print_section"))) {
            if (!onoff(v,&o->print_section)) return false;
        } else if (o->writer==COMPACT_WRITER && (!strcmp(list,"s") || !strcmp(list,"item_sep"))) {
            if (!*v || v[1]) return false; o->separator=*v;
        } else if (o->writer==COMPACT_WRITER && (!strcmp(list,"e") || !strcmp(list,"escape"))) {
            if (!strcmp(v,"c")) o->escape=C_ESCAPE;
            else if (!strcmp(v,"csv")) o->escape=CSV_ESCAPE;
            else if (!strcmp(v,"none")) o->escape=RAW_ESCAPE;
            else return false;
        } else return false;
        list=next;
    }
    return true;
}
static bool parse(struct Options *o,int argc,char **argv)
{
    for (int i=1;i<argc;i++) {
        const char *a=argv[i];
        if (!strcmp(a,"-show_packets")) o->section[PACKET]=true;
        else if (!strcmp(a,"-show_streams")) o->section[STREAM]=true;
        else if (!strcmp(a,"-show_format")) o->section[FORMAT]=true;
        else if (!strcmp(a,"-show_chapters")) o->section[CHAPTER]=true;
        else if (!strcmp(a,"-show_error")) o->section[ERROR_SECTION]=true;
        else if (!strcmp(a,"-show_data")) o->data=true;
        else if (!strcmp(a,"-count_packets")) o->count=true;
        else if (!strcmp(a,"-show_entries")) { if (++i==argc || !entries(o,argv[i])) return false; }
        else if (!strcmp(a,"-of") || !strcmp(a,"-output_format") || !strcmp(a,"-print_format")) {
            if (++i==argc || !writer(o,argv[i])) return false;
        } else if (!strcmp(a,"-show_optional_fields")) {
            if (++i==argc) return false;
            if (!strcmp(argv[i],"auto") || !strcmp(argv[i],"-1")) o->optional=-1;
            else if (!strcmp(argv[i],"never") || !strcmp(argv[i],"0")) o->optional=0;
            else if (!strcmp(argv[i],"always") || !strcmp(argv[i],"1")) o->optional=1;
            else return false;
        } else if (!strcmp(a,"-v") || !strcmp(a,"-loglevel")) { if (++i==argc) return false; }
        else if (!strcmp(a,"-hide_banner")) continue;
        else if (!strcmp(a,"-select_streams")) {
            if (++i==argc) return false;
            const char *s=argv[i];
            if (!numeric(s) && ((*s!='a' && *s!='v') || (s[1] && (s[1]!=':' || !numeric(s+2))))) return false;
            o->selector=s;
        } else {
            if (!strcmp(a,"-i")) { if (++i==argc) return false; a=argv[i]; }
            else if (a[0]=='-' && a[1]) return false;
            if (o->path) return false;
            o->path=a;
        }
    }
    if (!o->path) return false;
    o->pipe=!strcmp(o->path,"-") || !strcmp(o->path,"pipe:") || !strcmp(o->path,"pipe:0") || !strcmp(o->path,"fd:");
    return true;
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
    struct Options o={.optional=-1};
    if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"-help"))) { usage(stdout); return 0; }
    if (!parse(&o,argc,argv)) { usage(stderr); return 1; }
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
    free(p.chapters); free(p.tags.items); free(p.packets); free(bytes);
    return !ok;
}
