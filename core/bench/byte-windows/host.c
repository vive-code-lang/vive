#ifdef __linux__
#define _GNU_SOURCE
#endif
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#ifndef MAP_ANONYMOUS
#define MAP_ANONYMOUS MAP_ANON
#endif

bool vive_projected(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_measure(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_shared(uint8_t *,size_t,uint64_t *);
bool vive_captured(uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);
bool vive_custody(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

static size_t acquired, released;
void *window_malloc(size_t bytes) { void *p = malloc(bytes); acquired += p != NULL; return p; }
void window_free(void *p) { released += p != NULL; free(p); }

int main(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *mapping = mmap(NULL, 4 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(mapping != MAP_FAILED);
    assert(!mprotect(mapping, page, PROT_READ | PROT_WRITE));
    assert(!mprotect(mapping + 2*page, page, PROT_READ | PROT_WRITE));
    uint8_t *src = mapping + page - 6, *dst = mapping + 3*page - 8;
    memcpy(src, (uint8_t[]){11,22,33,44,55,66}, 6);
    const uint64_t sentinel = UINT64_C(0xdeadbeef);
    uint64_t out;
    for (uint64_t mode = 0; mode < 3; ++mode) {
        memset(dst, 17, 8); out = sentinel;
        assert(vive_projected(src,6,dst,8,2,4,mode,&out) == (mode==0));
        assert(out == (mode ? sentinel : 44+2+6*256+8*65536));
        assert(!memcmp(dst,(uint8_t[]){17,17,17,44,17,17,17,17},8));
    }
    memset(dst, 17, 8); out = sentinel;
    assert(!vive_projected(src,6,dst,8,3,4,0,&out));
    assert(!vive_projected(src,6,dst,8,1,2,0,&out)); /* inner window exceeds its parent */
    assert(out == sentinel && !memcmp(dst,(uint8_t[]){17,17,17,17,17,17,17,17},8));
    assert(vive_measure(src,6,dst,8,6,0,8,0,&out) && out == 0);
    assert(vive_measure(src,6,dst,8,3,3,7,1,&out) && out == 49);
    assert(vive_measure(NULL,0,NULL,0,0,0,0,0,&out) && out == 0);
    assert(vive_measure(mapping+page,0,mapping+3*page,0,0,0,0,0,&out) && out == 0);
    out = sentinel;
    assert(!vive_measure(src,6,dst,8,7,0,8,0,&out) && out == sentinel);
    assert(!vive_measure(src,6,dst,8,UINT64_MAX,2,0,0,&out) && out == sentinel);
    assert(!vive_measure(src,6,dst,8,1,UINT64_MAX,0,0,&out) && out == sentinel);
    assert(!vive_measure(NULL,0,NULL,0,1,0,0,0,&out) && out == sentinel);
    dst[0]=4;dst[1]=9;dst[2]=16;
    assert(vive_shared(dst,8,&out) && out == 13 && dst[0] == 13);
    assert(vive_captured(dst,8,7,1,&out) && out == 1 && dst[7] == 88);
    for (unsigned mode=0; mode<4; ++mode) {
        memset(dst, 17, 8);out=sentinel;
        /* Invalid range, admitted ordinary refusal, admitted fault, admitted success. */
        const uint64_t offset=mode ? 1 : UINT64_MAX, flag=mode==3 ? 0 : mode;
        assert(vive_custody(dst,8,offset,1,flag,&out) == (mode==3));
        assert(out == (mode==3 ? 90 : sentinel));
        assert(dst[1] == (mode ? 90 : 17));
        assert(acquired == mode+1 && released == acquired);
    }
    assert(!munmap(mapping,4*page));
}
