/* Independent deterministic protocol observer, not a database/network adapter.
 * Local custody and externally visible completion are deliberately separate. */
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_ticket(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static uint64_t controls[11];
static unsigned custody, aborts, releases, event_count;
static bool committed;
static char events[12][64];

static void event(const char *name, bool payload, uint64_t value) {
    if (event_count == 12) abort();
    if (payload) snprintf(events[event_count++],64,"%s:%" PRIu64,name,value);
    else snprintf(events[event_count++],64,"%s",name);
}
static void commit_external(void) {
    if (!committed) event("external:committed",false,0);
    committed = true;
}

bool vticket_begin(uint64_t key, uint64_t *handle, uint64_t *data) {
    (void)key;
    if (custody) abort();
    if (controls[0]) {
        *data = controls[1]; event("begin:err",true,*data); return false;
    }
    custody = 1; *handle = 41; *data = 0;
    event("begin:ok",false,0); return true;
}
bool vticket_submit(uint64_t txn, uint64_t *ticket, uint64_t *data) {
    if (custody != 1 || txn != 41) abort();
    custody = 2; *ticket = 1041; *data = controls[3];
    event("submit:attempt",false,0);
    if (!controls[2] || controls[4]) commit_external();
    event(controls[2] ? "submit:unknown" : "submit:ack",true,*data);
    return !controls[2];
}
bool vticket_poll(uint64_t ticket, uint64_t *data) {
    if (custody != 2 || ticket != 1041) abort();
    *data = controls[6];
    if (!controls[5]) commit_external();
    event(controls[5] ? "poll:unknown" : "poll:confirmed",true,*data);
    return !controls[5];
}
bool vticket_abort(uint64_t txn, uint64_t *data) {
    if (custody != 1 || txn != 41 || committed) abort();
    custody = 0; ++aborts;
    *data = controls[9] ? controls[10] : 0;
    event(controls[9] ? "abort:err" : "abort:ok",controls[9] != 0,*data);
    return !controls[9];
}
bool vticket_release(uint64_t ticket, uint64_t *data) {
    if (custody != 2 || ticket != 1041) abort();
    custody = 0; ++releases;
    /* Local tracking ends. The external effect remains committed or unresolved. */
    *data = controls[7] ? controls[8] : 0;
    event(controls[7] ? "release:err" : "release:ok",controls[7] != 0,*data);
    return !controls[7];
}
static uint64_t number(const char *arg) {
    char *end;
    unsigned long long n = strtoull(arg,&end,10);
    if (!*arg || *end || arg[0] == '-') abort();
    return (uint64_t)n;
}
int main(int argc, char **argv) {
    if (argc != 15) return 2;
    for (unsigned i=0; i<11; ++i) controls[i] = number(argv[i+4]);
    uint64_t tag=91, primary=92, secondary=93;
    bool ok = vive_ticket(number(argv[1]),number(argv[2]),number(argv[3]),
                          &tag,&primary,&secondary);
    if (!ok) {
        printf("{\"status\":\"trap\",\"output_unchanged\":%s",
               tag==91 && primary==92 && secondary==93 ? "true":"false");
    } else {
        const char *variants[]={"Confirmed","Unknown","Cleanup","Both","Open"};
        if (tag>4 || (tag!=3 && secondary!=0)) return 3;
        printf("{\"status\":\"returned\",\"variant\":\"%s\"",variants[tag]);
        if (tag==3) printf(",\"primary\":%" PRIu64 ",\"secondary\":%" PRIu64,primary,secondary);
        else printf(",\"%s\":%" PRIu64,tag ? "error":"value",primary);
    }
    printf(",\"events\":[");
    for (unsigned i=0;i<event_count;++i) printf("%s\"%s\"",i ? ",":"",events[i]);
    printf("],\"committed\":%s,\"aborts\":%u,\"releases\":%u,\"live\":%u}\n",
           committed ? "true":"false",aborts,releases,custody!=0);
    return 0;
}
