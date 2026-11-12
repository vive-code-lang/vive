/* Physical allocator observation only; no fixture outputs or algorithm model. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct { void *ptr; size_t bytes; } blocks[16];
static size_t requests[32];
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
    assert(bytes>=prior);
    void *p=observe_allocate(bytes);
    if (p && old) {
        assert(p!=old);
        memcpy(p,old,prior);
        observe_free(old);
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
    uint64_t first,second,seed,capacity,guard;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &first,&second,&seed,&capacity,&guard,&denied)==6) {
        assert(live_blocks==0);
        attempted=successful=released=0;
        uint64_t words[2]={987654321,987654322};
        bool ok=vive_sequential(first,second,seed,capacity,guard,words,words+1);
        if (!ok) for (unsigned i=0;i<2;++i) assert(words[i]==UINT64_C(987654321)+i);
        printf("{\"status\":\"%s\",\"words\":[",ok?"returned":"trap");
        if (ok) for (unsigned i=0;i<2;++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\"allocation_attempts\":%u,\"requested_bytes\":[",attempted);
        for (unsigned i=0;i<attempted;++i) printf("%s%zu",i?",":"",requests[i]);
        printf("],\"successful_allocations\":%u,\"released_blocks\":%u,\"live_blocks\":%u,\"physical_outputs\":[%" PRIu64 ",%" PRIu64 "]}\n",
               successful,released,live_blocks,words[0],words[1]);
        assert(live_blocks==0 && successful==released);
    }
    return 0;
}
