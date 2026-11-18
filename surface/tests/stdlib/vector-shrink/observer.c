/* Separate contraction-capable allocator observer; no fixture outputs/model. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct { void *ptr; size_t bytes; } blocks[16];
static size_t requests[32];
static struct { size_t old_bytes,new_bytes,copied_bytes; bool accepted; } resizes[32];
static unsigned resize_count;
static unsigned live_blocks, attempted, successful, released;
static int denied;

static unsigned block_index(void *p) {
    unsigned i=0;
    while (i<live_blocks && blocks[i].ptr!=p) ++i;
    assert(i<live_blocks);
    return i;
}
static void observe_free(void *p) {
    if (!p) return;
    unsigned i=block_index(p);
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
    blocks[live_blocks++].bytes=bytes;
    ++successful;
    return p;
}
static void *observe_resize(void *old,size_t bytes) {
    size_t prior=old ? blocks[block_index(old)].bytes : 0;
    assert(bytes>0 && resize_count<32);
    size_t copied=0;
    void *p=observe_allocate(bytes);
    if (p && old) {
        assert(p!=old);
        copied=prior<bytes ? prior : bytes;
        memcpy(p,old,copied);
        observe_free(old);
    }
    unsigned event=resize_count;
    resizes[event].old_bytes=prior;
    resizes[event].new_bytes=bytes;
    resizes[event].copied_bytes=copied;
    resizes[event].accepted=p!=NULL;
    ++resize_count;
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
    uint64_t count,initial_capacity,mode,guard;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &count,&initial_capacity,&mode,&guard,&denied)==5) {
        assert(live_blocks==0);
        attempted=successful=released=resize_count=0;
        uint64_t words[4]={987654321,987654322,987654323,987654324};
        bool ok=vive_vector(count,initial_capacity,mode,guard,words,words+1,words+2,words+3);
        if (!ok) for (unsigned i=0;i<4;++i) assert(words[i]==UINT64_C(987654321)+i);
        printf("{\"status\":\"%s\",\"words\":[",ok?"returned":"trap");
        if (ok) for (unsigned i=0;i<4;++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\"raw_words\":[");
        for (unsigned i=0;i<4;++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\"allocation_attempts\":%u,\"requested_bytes\":[",attempted);
        for (unsigned i=0;i<attempted;++i) printf("%s%zu",i?",":"",requests[i]);
        printf("],\"resize_events\":[");
        for (unsigned i=0;i<resize_count;++i)
            printf("%s[%zu,%zu,%zu,%s]",i?",":"",resizes[i].old_bytes,
                   resizes[i].new_bytes,resizes[i].copied_bytes,
                   resizes[i].accepted?"true":"false");
        printf("],\"successful_allocations\":%u,\"released_blocks\":%u,\"live_blocks\":%u}\n",
               successful,released,live_blocks);
        assert(live_blocks==0 && successful==released);
    }
    return 0;
}
