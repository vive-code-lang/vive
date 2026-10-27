/* Real-file observer independent of Core's modeled read positions. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_loop(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static uint64_t controls[10];
static FILE *reader;
static unsigned reads, closes, event_count;
static char events[8][64];
static void event(const char *name, bool payload, uint64_t value) {
    if (event_count == 8) abort();
    if (payload) snprintf(events[event_count++],64,"%s:%" PRIu64,name,value);
    else snprintf(events[event_count++],64,"%s",name);
}
bool vloop_open(uint64_t *handle, uint64_t *data) {
    if (reader) abort();
    if (controls[0]) { *data=controls[1]; event("open:err",true,*data); return false; }
    reader=tmpfile();
    if (!reader || controls[6]>3) abort();
    for (uint64_t i=0;i<controls[6];++i) {
        if (controls[7+i]>255 || fputc((int)controls[7+i],reader)==EOF) abort();
    }
    rewind(reader); *handle=1; *data=0; event("open:ok",false,0); return true;
}
bool vloop_read(uint64_t handle, uint64_t *data) {
    if (handle!=1 || !reader) abort();
    ++reads;
    if (controls[2] && reads==controls[2]) {
        *data=controls[3]; event("read:err",true,*data); return false;
    }
    int byte=fgetc(reader);
    if (byte==EOF) {
        if (ferror(reader)) abort();
        *data=0; event("read:err",true,0); return false;
    }
    *data=(uint64_t)byte; event("read:ok",true,*data); return true;
}
bool vloop_close(uint64_t handle, uint64_t *data) {
    if (handle!=1 || !reader || fclose(reader)) abort();
    reader=NULL; ++closes;
    *data=controls[4] ? controls[5] : 0;
    event(controls[4] ? "close:err":"close:ok",controls[4]!=0,*data);
    return !controls[4];
}
static uint64_t number(const char *arg) {
    char *end; unsigned long long n=strtoull(arg,&end,10);
    if (!*arg || *end || arg[0]=='-') abort();
    return (uint64_t)n;
}
int main(int argc,char **argv) {
    if (argc!=14) return 2;
    for (unsigned i=0;i<10;++i) controls[i]=number(argv[i+4]);
    uint64_t tag=91,primary=92,secondary=93;
    bool ok=vive_loop(number(argv[1]),number(argv[2]),number(argv[3]),&tag,&primary,&secondary);
    if (!ok) {
        printf("{\"status\":\"trap\",\"output_unchanged\":%s",
            tag==91 && primary==92 && secondary==93 ? "true":"false");
    } else {
        const char *variants[]={"Ok","Read","Cleanup","Both","Open"};
        if (tag>4 || (tag!=3 && secondary!=0)) return 3;
        printf("{\"status\":\"returned\",\"variant\":\"%s\"",variants[tag]);
        if (tag==3) printf(",\"primary\":%" PRIu64 ",\"secondary\":%" PRIu64,primary,secondary);
        else printf(",\"%s\":%" PRIu64,tag ? "error":"value",primary);
    }
    printf(",\"events\":[");
    for (unsigned i=0;i<event_count;++i) printf("%s\"%s\"",i ? ",":"",events[i]);
    printf("],\"finalizations\":%u,\"live\":%u}\n",closes,reader!=NULL);
    if (reader) fclose(reader); /* The leak remains observable above. */
    return 0;
}
