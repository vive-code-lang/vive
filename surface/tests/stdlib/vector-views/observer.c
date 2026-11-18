/* Physical allocation/free callbacks only; no fixture outputs or algorithm model. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct { void *ptr; size_t bytes; unsigned attempt; } blocks[16];
static size_t requests[32];
static struct { int attempt; size_t bytes; bool from_resize; } frees[32];
static unsigned free_calls;
static bool from_resize;
static unsigned live_blocks, attempted, successful, released;
static int denied;

static unsigned block_index(void *p) {
    unsigned i=0;
    while (i<live_blocks && blocks[i].ptr!=p) ++i;
    assert(i<live_blocks);
    return i;
}
static void observe_free(void *p) {
    assert(free_calls<32);
    unsigned event=free_calls++;
    frees[event].from_resize=from_resize;
    if (!p) {
        frees[event].attempt=-1;
        frees[event].bytes=0;
        return;
    }
    unsigned i=block_index(p);
    frees[event].attempt=(int)blocks[i].attempt;
    frees[event].bytes=blocks[i].bytes;
    blocks[i]=blocks[--live_blocks];
    ++released;
    free(p);
}
static void *observe_allocate(size_t bytes) {
    assert(bytes>0 && attempted<32);
    unsigned attempt=attempted++;
    requests[attempt]=bytes;
    if (denied>=0 && attempt==(unsigned)denied) return NULL;
    void *p=malloc(bytes);
    assert(p && live_blocks<16);
    memset(p,0xa5,bytes);
    blocks[live_blocks].ptr=p;
    blocks[live_blocks].bytes=bytes;
    blocks[live_blocks++].attempt=attempt;
    ++successful;
    return p;
}
static void *observe_resize(void *old,size_t bytes) {
    size_t prior=old ? blocks[block_index(old)].bytes : 0;
    assert(bytes>=prior);
    void *p=observe_allocate(bytes);
    if (p && old) {
        assert(p!=old);
        memcpy(p,old,prior);
        from_resize=true;
        observe_free(old);
        from_resize=false;
    }
    return p;
}
static void *observe_zero(size_t n,size_t width) {
    assert(!width || n<=SIZE_MAX/width);
    void *p=observe_allocate(n*width);
    if (p) memset(p,0,n*width);
    return p;
}
#define VV_MALLOC observe_allocate
#define VV_CALLOC observe_zero
#define VV_REALLOC observe_resize
#define VV_FREE observe_free
#include "unit.c"

int main(void) {
    uint64_t mode,first,second,raw;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &mode,&first,&second,&raw,&denied)==5) {
        assert(live_blocks==0);
        attempted=successful=released=free_calls=0;
        from_resize=false;
        uint64_t words[4]={987654321,987654322,987654323,987654324};
        bool ok=vive_vector(mode,first,second,raw,words,words+1,words+2,words+3);
        if (!ok) for (unsigned i=0;i<4;++i) assert(words[i]==UINT64_C(987654321)+i);
        printf("{\"status\":\"%s\",\"words\":[",ok?"returned":"trap");
        if (ok) for (unsigned i=0;i<4;++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\"raw_words\":[");
        for (unsigned i=0;i<4;++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\"allocation_attempts\":%u,\"requested_bytes\":[",attempted);
        for (unsigned i=0;i<attempted;++i) printf("%s%zu",i?",":"",requests[i]);
        printf("],\"free_calls\":%u,\"free_events\":[",free_calls);
        for (unsigned i=0;i<free_calls;++i)
            printf("%s[%d,%zu,%s]",i?",":"",frees[i].attempt,frees[i].bytes,
                   frees[i].from_resize?"true":"false");
        printf("],\"successful_allocations\":%u,\"released_blocks\":%u,\"live_blocks\":%u}\n",
               successful,released,live_blocks);
        assert(live_blocks==0 && successful==released);
    }
    return 0;
}
