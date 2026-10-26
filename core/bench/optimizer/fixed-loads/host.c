#define _GNU_SOURCE
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_observe(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_extents(const uint64_t *, size_t, const uint64_t *, size_t, uint64_t *);
bool vive_extreme(const uint64_t *, size_t, uint64_t *);
bool vive_nested(const uint64_t *, size_t, uint64_t *);
bool vive_owned(uint64_t, uint64_t *);
bool vive_long_pick(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_picked(const uint64_t *, size_t, uint64_t, uint64_t *);
bool vive_borrowed(uint64_t, uint64_t *);
bool vive_many(const uint64_t *, size_t, uint64_t *);

static int denial=-1, attempts, created, released, order[2];
static void *addresses[2];

static void *remember(void *p) {
    if (p) {
        assert(created < 2);
        addresses[created++] = p;
    }
    return p;
}
void *test_malloc(size_t n) {
    return attempts++ == denial ? NULL : remember(malloc(n));
}
void *test_calloc(size_t n, size_t s) {
    return attempts++ == denial ? NULL : remember(calloc(n,s));
}
void test_free(void *p) {
    if (!p) return;
    int id = p == addresses[0] ? 0 : 1;
    assert(id < created && p == addresses[id] && released < 2);
    order[released++] = id;
    free(p);
}
static void reset(int denied) {
    attempts=created=released=0;
    denial=denied;
}

static uint64_t observed(const uint64_t *words, size_t n, bool middle) {
    uint64_t slots[]={11,22,33,44}, status=0;
    const size_t index[]={2,0,4,6};
    for (size_t i=middle ? 1 : 0; i<4; ++i) {
        if (index[i] >= n) { status=9+i; break; }
        slots[i]=words[index[i]];
    }
    for (size_t i=0; i<4; ++i) status=257*status+slots[i];
    return status;
}

int main(void) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map=mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(map != MAP_FAILED && mprotect(map+page,page,PROT_READ|PROT_WRITE) == 0);
    uint64_t *end=(uint64_t *)(map+2*page);
    for (size_t i=1; i<=80; ++i) end[-(ptrdiff_t)i]=UINT64_MAX-31*i;
    assert(mprotect(map+page,page,PROT_READ)==0);
    size_t calls=0;
    for (size_t n=0; n<=21; ++n) {
        const uint64_t *p=end-n;
        for (uint64_t mode=0; mode<2; ++mode) {
            uint64_t out=13;
            assert(vive_observe(p,n,mode,&out) && out==observed(p,n,mode)); ++calls;
            size_t first = mode ? 7 : 3;
            uint64_t wanted = n > 9 ? p[9] + 100 : n > first ? p[n-1] : 29;
            assert(vive_picked(p,n,mode,&out) && out==wanted); ++calls;
        }
        uint64_t out=13;
        assert(vive_extreme(p,n,&out) && out==(n?p[0]:31)+41); ++calls;
        assert(vive_many(p,n,&out) && out==(n>=19?p[18] : n?p[n-1]:77)); ++calls;
        for (size_t k=0;k<=n;++k) {
            out=13;
            bool ok=vive_extents(p,n,p,k,&out);
            assert(ok==(n>=3 && k>=3) && out==(ok ? p[1]+p[0]+p[2] : 13)); ++calls;
        }
        for (int denied=-1;denied<2;++denied) {
            reset(denied); out=13;
            bool ok=vive_nested(p,n,&out);
            assert(ok==(denied<0 && n>=3) && out==(ok ? p[0]+p[1]+p[2] : 13));
            assert(attempts==(denied==0?1:2) && created==(denied<0?2:denied) && released==created);
            for (int j=0;j<released;j++) assert(order[j]==released-j-1);
            ++calls;
        }
        reset(-1); out=13;
        assert(vive_owned(n,&out)==(n>=3) && out==(n>=3 ? 0 : 13) && released==created); ++calls;
        reset(-1); out=13;
        assert(vive_borrowed(n,&out) && out==(n>3 ? 100 : n>1 ? 0 : 29) && released==created); ++calls;
    }
    const size_t first[]={2,17,18,64,65,66,67,68};
    for (size_t n=0; n<=71; ++n) {
        const uint64_t *p=end-n;
        for (size_t mode=0; mode<sizeof first/sizeof *first; ++mode) {
            uint64_t out=13;
            uint64_t wanted=n>68 ? p[68]+131 : n>first[mode] ? p[n-1] : 45;
            assert(vive_long_pick(p,n,mode,&out) && out==wanted); ++calls;
        }
    }
    assert(munmap(map,3*page)==0);
    printf("%zu guarded-page calls passed; short prefixes, mid-entry, aliases, maximum indices and releases agree.\n",calls);
}
