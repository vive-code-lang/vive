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

struct outcome { bool ok; uint64_t code; bool prefix; };
struct script { unsigned count; struct outcome flush[2], terminal; bool terminal_discard; struct outcome opening, queuing; };
/* Configuration only: no expected input, score, event, state or sink table. */
static const struct script scripts[16] = {
    {1, {{true,0,false}}, {true,0,false}, false, {true,0,false}, {true,0,false}},
    {1, {{false,0,false}}, {true,0,false}, true, {true,0,false}, {true,0,false}},
    {2, {{false,7,false},{true,0,false}}, {true,0,false}, false, {true,0,false}, {true,0,false}},
    {2, {{false,0,false},{false,9,false}}, {false,5,false}, true, {true,0,false}, {true,0,false}},
    {0, {{false,0,false}}, {true,0,false}, true, {true,0,false}, {true,0,false}},
    {0, {{false,0,false}}, {false,0,false}, true, {true,0,false}, {true,0,false}},
    {1, {{true,0,false}}, {false,0,false}, false, {true,0,false}, {true,0,false}},
    {1, {{false,0,false}}, {false,7,false}, true, {true,0,false}, {true,0,false}},
    {0, {{false,0,false}}, {true,0,false}, false, {false,0,false}, {true,0,false}},
    {0, {{false,0,false}}, {true,0,false}, false, {false,63,false}, {true,0,false}},
    {0, {{false,0,false}}, {true,0,false}, false, {true,0,false}, {false,7,false}},
    {0, {{false,0,false}}, {false,7,false}, false, {true,0,false}, {false,0,false}},
    {2, {{false,7,true},{true,0,false}}, {true,0,false}, false, {true,0,false}, {true,0,false}},
    {1, {{false,0,true}}, {true,0,false}, true, {true,0,false}, {true,0,false}},
    {2, {{false,0,true},{false,9,false}}, {false,5,false}, true, {true,0,false}, {true,0,false}},
    {2, {{false,7,true},{true,0,false}}, {false,0,false}, false, {true,0,false}, {true,0,false}}
};
enum phase { ABSENT, DEAD, CLEAN, DIRTY };
struct snapshot { enum phase phase; uint8_t queue[2]; size_t count; uint64_t identity; bool live; };
static struct {
    bool configured, opened;
    struct script script;
    unsigned next_flush;
    int fd;
    char path[80];
    uint64_t identity;
    enum phase phase;
    uint8_t queue[2], discarded[2];
    size_t queued, discarded_count;
    struct { uint8_t bytes[2]; size_t count; ssize_t result; } transfers[16];
    char events[16][96]; unsigned event_count;
    struct snapshot states[16]; unsigned state_count;
    unsigned open_attempts, opens, write_attempts, writes, close_attempts, closes;
    unsigned queue_calls, flush_calls, terminals, observer_opens, observer_closes;
} writer = {.fd = -1};

static void cleanup(void) {
    if (writer.fd >= 0) { close(writer.fd); writer.fd = -1; }
    if (writer.path[0]) { unlink(writer.path); writer.path[0] = 0; }
}
static void fatal(const char *message) {
    fprintf(stderr, "buffered-writer actor FATAL/unqualified: %s (errno=%d)\n", message, errno);
    exit(70);
}
static void event(const char *format, ...) {
    if (writer.event_count == 16) fatal("event capacity");
    va_list args; va_start(args,format);
    int n = vsnprintf(writer.events[writer.event_count++],96,format,args);
    va_end(args); if (n < 0 || n >= 96) fatal("event formatting");
    if (writer.state_count == 16) fatal("state capacity");
    struct snapshot *s = &writer.states[writer.state_count++];
    s->phase = writer.phase; s->count = writer.queued;
    memcpy(s->queue,writer.queue,2); s->identity = writer.identity; s->live = writer.fd >= 0;
}
static void require_writer(uint64_t handle, enum phase phase, uint64_t *data) {
    if (!writer.configured || !writer.opened || handle != writer.identity ||
        writer.fd < 0 || writer.phase != phase || !data) fatal("invalid identity, phase, liveness or output");
}
void bw_actor_begin(unsigned index) {
    if (index >= 16 || writer.configured) fatal("invalid/repeated configuration");
    writer.configured = true; writer.script = scripts[index];
    if (atexit(cleanup)) fatal("atexit registration");
}
bool bw_open(uint64_t *handle, uint64_t *data) {
    if (!writer.configured || writer.opened || !handle || !data) fatal("invalid/repeated acquisition");
    ++writer.open_attempts;
    if (!writer.script.opening.ok) {
        writer.phase = ABSENT; *handle = 0; *data = writer.script.opening.code;
        event("open-refuse:%" PRIu64,*data); return false;
    }
    strcpy(writer.path,"/tmp/vive-buffered-writer-XXXXXX");
    writer.fd = mkstemp(writer.path);
    if (writer.fd < 0) { writer.path[0] = 0; fatal("mkstemp"); }
    ++writer.opens; writer.opened = true; writer.identity = 17; writer.phase = CLEAN;
    *handle = writer.identity; *data = 0;
    event("open:W%" PRIu64,writer.identity); return true;
}
bool bw_queue(uint64_t handle, uint64_t a, uint64_t b, uint64_t *data) {
    require_writer(handle,CLEAN,data);
    if (writer.queued || a > 255 || b > 255) fatal("invalid queue extent/byte");
    ++writer.queue_calls;
    if (!writer.script.queuing.ok) {
        *data = writer.script.queuing.code;
        event("queue-refuse:W%" PRIu64 ":%" PRIu64,handle,*data); return false;
    }
    writer.queue[0] = (uint8_t)a; writer.queue[1] = (uint8_t)b;
    writer.queued = 2; writer.phase = DIRTY; *data = 0;
    event("queue:W%" PRIu64 ":%u,%u",handle,(unsigned)writer.queue[0],(unsigned)writer.queue[1]);
    return true;
}
static void byte_text(char text[8], const uint8_t *data, size_t count) {
    if (count < 1 || count > 2) fatal("invalid pending byte extent");
    if (count == 1) snprintf(text,8,"%u",(unsigned)data[0]);
    else snprintf(text,8,"%u,%u",(unsigned)data[0],(unsigned)data[1]);
}
static void write_pending(size_t count) {
    if (!count || count > writer.queued || count > 2 || writer.write_attempts == 16) fatal("invalid write extent/capacity");
    unsigned index = writer.write_attempts++;
    writer.transfers[index].count = count;
    memcpy(writer.transfers[index].bytes,writer.queue,count);
    ssize_t result = write(writer.fd,writer.queue,count);
    writer.transfers[index].result = result;
    if (result != (ssize_t)count) fatal("write count differs from explicit request; progress path unqualified");
    ++writer.writes;
}
bool bw_flush(uint64_t handle, uint64_t *data) {
    require_writer(handle,DIRTY,data);
    if (writer.queued < 1 || writer.queued > 2 || writer.next_flush >= writer.script.count) fatal("flush outside configured bounded script");
    ++writer.flush_calls; struct outcome result = writer.script.flush[writer.next_flush++];
    if (result.prefix) {
        if (result.ok || writer.queued != 2) fatal("prefix action requires two pending bytes and adapter stop");
        uint8_t prefix = writer.queue[0];
        write_pending(1);
#ifndef PREFIX_REPLAY
        writer.queue[0] = writer.queue[1]; writer.queued = 1;
#endif
        *data = result.code;
        event("write-prefix:W%" PRIu64 ":%u:err%" PRIu64,handle,(unsigned)prefix,result.code);
        return false;
    }
    if (!result.ok) {
        *data = result.code;
#ifdef REFUSAL_MUTATE
        /* Admitted foreign-data fault only: same identity, phase and Code. */
        writer.queue[0] ^= 1;
#endif
        event("refuse:W%" PRIu64 ":%" PRIu64,handle,result.code); return false;
    }
    char written[8]; byte_text(written,writer.queue,writer.queued);
    write_pending(writer.queued);
    writer.queued = 0; writer.phase = CLEAN; *data = 0;
    event("write:W%" PRIu64 ":%s",handle,written); return true;
}
static bool terminal(uint64_t handle, uint64_t *data, bool discard) {
    require_writer(handle,discard ? DIRTY : CLEAN,data);
    if (discard ? (writer.queued < 1 || writer.queued > 2) : writer.queued != 0) fatal("terminal queue mismatch");
    size_t pending = writer.queued; char discarded[8];
    if (discard) byte_text(discarded,writer.queue,pending);
    ++writer.close_attempts;
    int fd = writer.fd; writer.fd = -1;
    if (close(fd)) fatal("real descriptor close failed; terminal outcome unqualified");
    ++writer.closes; ++writer.terminals;
    if (discard) { memcpy(writer.discarded,writer.queue,pending); writer.discarded_count = pending; }
    writer.queued = 0; writer.phase = DEAD;
    struct outcome result = writer.script.terminal_discard == discard
        ? writer.script.terminal : (struct outcome){true,0,false};
    *data = result.ok ? 0 : result.code;
    char outcome[32];
    if (result.ok) strcpy(outcome,"ok");
    else snprintf(outcome,sizeof outcome,"err%" PRIu64,result.code);
    if (discard) event("discard:W%" PRIu64 ":%s:%s",handle,discarded,outcome);
    else event("close:W%" PRIu64 ":%s",handle,outcome);
    return result.ok;
}
bool bw_close(uint64_t handle, uint64_t *data) { return terminal(handle,data,false); }
bool bw_discard(uint64_t handle, uint64_t *data) { return terminal(handle,data,true); }

static const char *phase_name(enum phase p) { return p == ABSENT ? "Absent" : p == CLEAN ? "Clean" : p == DIRTY ? "Dirty" : "Dead"; }
static void bytes_json(const uint8_t *data, size_t count) {
    putchar('[');
    for (size_t i = 0; i < count; ++i) printf("%s%u",i ? "," : "",(unsigned)data[i]);
    putchar(']');
}
void bw_actor_report(void) {
    if (!writer.configured) fatal("observer not configured");
    uint8_t sink[4096]; size_t size = 0; bool file_observed = false;
    if (writer.path[0]) {
        if (!writer.opened) fatal("file without acquired writer");
        int fd = open(writer.path,O_RDONLY); if (fd < 0) fatal("observer open");
        ++writer.observer_opens;
        for (;;) {
            if (size == sizeof sink) fatal("observer sink capacity");
            ssize_t count = read(fd,sink+size,sizeof sink-size);
            if (count < 0 && errno == EINTR) continue;
            if (count < 0) fatal("observer read");
            if (!count) break;
            size += (size_t)count;
        }
        if (close(fd)) fatal("observer close");
        ++writer.observer_closes; file_observed = true;
    } else if (writer.opened || writer.fd >= 0) fatal("acquired writer missing actual file");
    printf("{\"writer_identity\":");
    if (writer.opened) printf("\"W%" PRIu64 "\"",writer.identity); else printf("null");
    printf(",\"handle\":%" PRIu64 ",\"fd\":%d,\"final_live\":%s,\"phase\":\"%s\",\"file_observed\":%s,\"queue\":",
           writer.identity,writer.fd,writer.fd >= 0 ? "true" : "false",phase_name(writer.phase),file_observed ? "true" : "false");
    bytes_json(writer.queue,writer.queued);
    printf(",\"sink\":"); bytes_json(sink,size);
    printf(",\"discarded\":"); bytes_json(writer.discarded,writer.discarded_count);
    printf(",\"actual_write_requests\":[");
    for (unsigned i = 0; i < writer.write_attempts; ++i) {
        if (i) putchar(',');
        bytes_json(writer.transfers[i].bytes,writer.transfers[i].count);
    }
    printf("],\"actual_write_results\":[");
    for (unsigned i = 0; i < writer.write_attempts; ++i) printf("%s%zd",i ? "," : "",writer.transfers[i].result);
    printf("],\"events\":[");
    for (unsigned i = 0; i < writer.event_count; ++i) printf("%s\"%s\"",i ? "," : "",writer.events[i]);
    printf("],\"states\":[");
    for (unsigned i = 0; i < writer.state_count; ++i) {
        struct snapshot *s = &writer.states[i];
        printf("%s[\"%s\",",i ? "," : "",phase_name(s->phase)); bytes_json(s->queue,s->count); putchar(']');
    }
    printf("],\"state_identities\":[");
    for (unsigned i = 0; i < writer.state_count; ++i) printf("%s%" PRIu64,i ? "," : "",writer.states[i].identity);
    printf("],\"state_liveness\":[");
    for (unsigned i = 0; i < writer.state_count; ++i) printf("%s%s",i ? "," : "",writer.states[i].live ? "true" : "false");
    printf("],\"terminal_count\":%u,\"counts\":{\"open_attempts\":%u,\"writer_opens\":%u,\"write_attempts\":%u,\"writes\":%u,\"close_attempts\":%u,\"closes\":%u,\"queue_calls\":%u,\"flush_calls\":%u,\"observer_opens\":%u,\"observer_closes\":%u}}",
           writer.terminals,writer.open_attempts,writer.opens,writer.write_attempts,writer.writes,writer.close_attempts,writer.closes,
           writer.queue_calls,writer.flush_calls,writer.observer_opens,writer.observer_closes);
}
bool bw_actor_end(void) {
    bool settled = writer.fd < 0 && writer.queued == 0 && (writer.phase == ABSENT || writer.phase == DEAD);
    if (writer.fd >= 0) { if (close(writer.fd)) fatal("harness leak cleanup close"); writer.fd = -1; }
    if (writer.path[0] && unlink(writer.path)) fatal("owned temporary file unlink");
    writer.path[0] = 0; return settled;
}
