/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "writer_actor.h"
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum phase { ABSENT, CLEAN, DIRTY, UNCERTAIN, DEAD };
struct stimulus { unsigned arm, prefix; uint64_t code; bool confirmed, release_error, core_refusal, close_error; };
/* Adapter stimuli only. No expected score, Source policy, byte or event oracle. */
static const struct stimulus scenarios[] = {
    {.prefix=2}, {.arm=1, .prefix=1, .code=7},
    {.arm=2}, {.arm=2, .prefix=2},
    {.arm=2, .prefix=1, .release_error=true}, {.arm=2, .prefix=2, .confirmed=true},
    {.prefix=2}, {.core_refusal=true},
    {.arm=2, .code=64}, {.prefix=2, .close_error=true}
};
struct snapshot { enum phase phase; uint8_t bytes[2]; size_t count; bool live; };
static struct {
    bool configured, opened;
    struct stimulus stimulus;
    int fd; char path[96]; enum phase phase;
    uint8_t queue[2], discarded[2], released[2], selected_pending[2];
    size_t count, discarded_count, released_count, written, selected_pending_count;
    struct {uint8_t bytes[2]; size_t count; ssize_t result;} transfers[16];
    char events[32][96]; struct snapshot states[32]; unsigned event_count;
    unsigned opens, queue_calls, flush_calls, retry_calls, resolve_calls;
    unsigned discard_calls, release_calls, clean_close_calls;
    unsigned write_attempts, writes, close_attempts, closes, observer_opens, observer_closes;
} w = {.fd=-1};
static const char *phase_name(enum phase p) {
    static const char *names[]={"Absent","Clean","Dirty","Uncertain","Dead"}; return names[p];
}
static void cleanup(void) {
    if(w.fd>=0) {close(w.fd);w.fd=-1;}
    if(w.path[0]) {unlink(w.path);w.path[0]=0;}
}
static void fatal(const char *message) {
    fprintf(stderr,"uncertain-writer FATAL/unqualified: %s (errno=%d)\n",message,errno); exit(70);
}
static void event(const char *format, ...) {
    if(w.event_count==32) fatal("event capacity");
    unsigned i=w.event_count++; va_list args;va_start(args,format);
    int n=vsnprintf(w.events[i],96,format,args);va_end(args);
    if(n<0 || n>=96) fatal("event formatting");
    w.states[i].phase=w.phase;w.states[i].count=w.count;w.states[i].live=w.fd>=0;
    memcpy(w.states[i].bytes,w.queue,2);
}
static void require(uint64_t handle,enum phase phase,const void *out) {
    if(!w.configured || !w.opened || handle!=17 || w.fd<0 || w.phase!=phase || !out)
        fatal("invalid identity, phase, liveness or output");
}
static void byte_text(char text[8],const uint8_t *bytes,size_t count) {
    if(count==1) snprintf(text,8,"%u",(unsigned)bytes[0]);
    else if(count==2) snprintf(text,8,"%u,%u",(unsigned)bytes[0],(unsigned)bytes[1]);
    else fatal("byte extent");
}
void bw_actor_begin(unsigned scenario) {
    if(w.configured || scenario>=sizeof scenarios/sizeof scenarios[0]) fatal("configuration");
    w.configured=true;w.stimulus=scenarios[scenario];
    if(atexit(cleanup)) fatal("atexit");
}
bool bw_open(uint64_t *handle,uint64_t *data) {
    if(!w.configured || w.opened || !handle || !data) fatal("acquisition");
    strcpy(w.path,"/tmp/vive-uncertain-writer-XXXXXX");w.fd=mkstemp(w.path);
    if(w.fd<0) {w.path[0]=0;fatal("mkstemp");}
    w.opened=true;++w.opens;w.phase=CLEAN;*handle=17;*data=0;event("open:W17");return true;
}
bool bw_queue(uint64_t handle,uint64_t a,uint64_t b,uint64_t *data) {
    require(handle,CLEAN,data);if(w.count || a>255 || b>255) fatal("queue extent/byte");
    ++w.queue_calls;w.queue[0]=(uint8_t)a;w.queue[1]=(uint8_t)b;w.count=2;w.phase=DIRTY;*data=0;
    event("queue:W17:%u,%u",(unsigned)w.queue[0],(unsigned)w.queue[1]);return true;
}
static void write_bytes(size_t count) {
    if(!count || count>w.count || count>2 || w.write_attempts==16) fatal("write extent/capacity");
    unsigned i=w.write_attempts++;w.transfers[i].count=count;memcpy(w.transfers[i].bytes,w.queue,count);
    ssize_t n=write(w.fd,w.queue,count);w.transfers[i].result=n;
    if(n!=(ssize_t)count) fatal("OS write/short path unqualified");
    ++w.writes;w.written+=(size_t)n;
}
static void close_fd(void) {
    ++w.close_attempts;int fd=w.fd;w.fd=-1;
    if(close(fd)) fatal("actual close failed");
    ++w.closes;
}
bool bw_flush_outcome(uint64_t handle,uint64_t *tag,uint64_t *code) {
    require(handle,DIRTY,tag);if(!code || w.count!=2) fatal("flush outputs/extent");++w.flush_calls;
    if(w.stimulus.core_refusal) {
        uint64_t ignored; (void)bw_discard(handle,&ignored);
        /* Both raw outputs stay untouched on the consumed Core refusal. */
        return false;
    }
    unsigned prefix=w.stimulus.prefix;char text[8];
    if(prefix) {
        byte_text(text,w.queue,prefix);write_bytes(prefix);
        if(w.stimulus.arm==0) {w.count=0;event("write:W17:%s",text);}
        else if(w.stimulus.arm==1) {
            w.queue[0]=w.queue[1];w.count=1;event("write-prefix:W17:%s",text);
        } else event("write-unreceipted:W17:%s",text);
    }
    *tag=w.stimulus.arm;*code=w.stimulus.code;
    if(*tag==0) {w.phase=CLEAN;event("cleaned:W17");}
    else if(*tag==1) {
        memcpy(w.selected_pending,w.queue,w.count);w.selected_pending_count=w.count;
        event("pending:W17:%" PRIu64,*code);
    }
    else {w.phase=UNCERTAIN;event("unknown:W17:%" PRIu64,*code);}
    return true;
}
bool bw_retry_known(uint64_t handle,uint64_t *data) {
    require(handle,DIRTY,data);++w.retry_calls;char text[8];byte_text(text,w.queue,w.count);
    write_bytes(w.count);w.count=0;w.phase=CLEAN;*data=0;event("write:W17:%s",text);return true;
}
bool bw_resolve(uint64_t handle,uint64_t *data) {
    require(handle,UNCERTAIN,data);++w.resolve_calls;
    if(!w.stimulus.confirmed || w.written!=2) {
        *data=63;event("resolve-refuse:W17:63");return false;
    }
    w.count=0;w.phase=CLEAN;*data=0;event("resolve-complete:W17");return true;
}
bool bw_close(uint64_t handle,uint64_t *data) {
    require(handle,CLEAN,data);if(w.count) fatal("Clean carries queue");++w.clean_close_calls;
    close_fd();w.phase=DEAD;
    if(w.stimulus.close_error) { *data=7;event("close:W17:err7");return false; }
    *data=0;event("close:W17:ok");return true;
}
bool bw_discard(uint64_t handle,uint64_t *data) {
    require(handle,DIRTY,data);++w.discard_calls;char text[8];byte_text(text,w.queue,w.count);
    memcpy(w.discarded,w.queue,w.count);w.discarded_count=w.count;
    close_fd();w.count=0;w.phase=DEAD;*data=0;event("discard:W17:%s:ok",text);return true;
}
bool bw_release_unknown(uint64_t handle,uint64_t *data) {
    require(handle,UNCERTAIN,data);++w.release_calls;
#ifdef RELEASE_REPLAY
    /* Deliberate observer-detectable adapter fault: legal live identity/phase,
       unchanged Source report, but forbidden replay of unreceipted data. */
    char text[8];byte_text(text,w.queue,w.count);write_bytes(w.count);event("write-unknown-replay:W17:%s",text);
#endif
    memcpy(w.released,w.queue,w.count);w.released_count=w.count;
    close_fd();w.count=0;w.phase=DEAD;*data=w.stimulus.release_error?7:0;
    if(w.stimulus.release_error) event("release:W17:err7");else event("release:W17:ok");
    return !w.stimulus.release_error;
}
static void bytes_json(const uint8_t *bytes,size_t count) {
    putchar('[');for(size_t i=0;i<count;++i) printf("%s%u",i?",":"",(unsigned)bytes[i]);putchar(']');
}
void bw_actor_report(void) {
    if(!w.configured) fatal("observer configuration");
    uint8_t sink[4096];size_t size=0;bool observed=false;
    if(w.path[0]) {
        int fd=open(w.path,O_RDONLY);if(fd<0) fatal("observer open");++w.observer_opens;
        for(;;) {
            if(size==sizeof sink) fatal("sink capacity");
            ssize_t n=read(fd,sink+size,sizeof sink-size);
            if(n<0 && errno==EINTR) continue;
            if(n<0) fatal("observer read");
            if(!n) break;
            size+=(size_t)n;
        }
        if(close(fd)) fatal("observer close");
        ++w.observer_closes;observed=true;
    }
    printf("{\"writer_identity\":%s,\"handle\":%u,\"fd\":%d,\"final_live\":%s,\"phase\":\"%s\",\"file_observed\":%s,\"queue\":",
        w.opened?"\"W17\"":"null",w.opened?17u:0u,w.fd,w.fd>=0?"true":"false",phase_name(w.phase),observed?"true":"false");
    bytes_json(w.queue,w.count);printf(",\"sink\":");bytes_json(sink,size);
    printf(",\"discarded\":");bytes_json(w.discarded,w.discarded_count);
    printf(",\"released_tracking_bytes\":");bytes_json(w.released,w.released_count);
    printf(",\"known_pending_after_selection\":");bytes_json(w.selected_pending,w.selected_pending_count);
    printf(",\"safe_replay_suffix\":null,\"actual_write_requests\":[");
    for(unsigned i=0;i<w.write_attempts;++i) {if(i) putchar(',');bytes_json(w.transfers[i].bytes,w.transfers[i].count);}
    printf("],\"actual_write_results\":[");for(unsigned i=0;i<w.write_attempts;++i) printf("%s%zd",i?",":"",w.transfers[i].result);
    printf("],\"events\":[");for(unsigned i=0;i<w.event_count;++i) printf("%s\"%s\"",i?",":"",w.events[i]);
    printf("],\"custody_path\":[");for(unsigned i=0;i<w.event_count;++i) printf("%s\"%s\"",i?",":"",phase_name(w.states[i].phase));
    printf("],\"states\":[");for(unsigned i=0;i<w.event_count;++i) {
        printf("%s[\"%s\",",i?",":"",phase_name(w.states[i].phase));bytes_json(w.states[i].bytes,w.states[i].count);putchar(']');
    }
    printf("],\"state_identities\":[");for(unsigned i=0;i<w.event_count;++i) printf("%s17",i?",":"");
    printf("],\"state_liveness\":[");for(unsigned i=0;i<w.event_count;++i) printf("%s%s",i?",":"",w.states[i].live?"true":"false");
    printf("],\"terminal_count\":%u,\"counts\":{\"open_attempts\":%u,\"writer_opens\":%u,\"queue_calls\":%u,\"flush_outcome_calls\":%u,\"retry_calls\":%u,\"resolve_calls\":%u,\"release_calls\":%u,\"dirty_discard_calls\":%u,\"unknown_release_calls\":%u,\"clean_close_calls\":%u,\"write_attempts\":%u,\"writes\":%u,\"close_attempts\":%u,\"closes\":%u,\"observer_opens\":%u,\"observer_closes\":%u}}",
        w.closes,w.opens,w.opens,w.queue_calls,w.flush_calls,w.retry_calls,w.resolve_calls,w.release_calls,w.discard_calls,w.release_calls,w.clean_close_calls,
        w.write_attempts,w.writes,w.close_attempts,w.closes,w.observer_opens,w.observer_closes);
}
bool bw_actor_end(void) {
    bool settled=w.fd<0 && w.count==0 && (w.phase==ABSENT || w.phase==DEAD);
    cleanup();return settled;
}
