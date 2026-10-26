// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef __APPLE__
#define _GNU_SOURCE
#endif
#undef NDEBUG
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

bool vive_hflip_row(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);

static const uint64_t sentinel = UINT64_C(0xd45817a2a900709b);
static const uint8_t fill = 0xa6;
static unsigned successes, refusals;

static uint8_t *guarded(size_t page)
{
    uint8_t *base = mmap(NULL, 4*page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    assert(base != MAP_FAILED && !mprotect(base+page,2*page,PROT_READ|PROT_WRITE));
    return base;
}

static void reject(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                   uint64_t pixels, uint64_t step)
{
    uint64_t written = sentinel;
    assert(!vive_hflip_row(src,src_len,dst,dst_len,pixels,step,&written));
    assert(written == sentinel);
    ++refusals;
}

static void row(uint8_t *source, uint8_t *target, size_t room, unsigned width, unsigned step,
                unsigned variant)
{
    size_t n = (size_t)width * step;
    size_t src_len = n + ((variant & 2) ? 11 : 0);
    size_t dst_len = n + ((variant & 2) ? 17 : 0);
    assert(src_len<=room && dst_len<=room);
    uint8_t *src = source + (variant & 1 ? room - src_len : 0);
    uint8_t *dst = target + (variant & 1 ? room - dst_len : 0);
    memset(source,0xd3,room);
    memset(target,fill,room);
    for (unsigned i=0;i<width;++i)
        for (unsigned c=0;c<step;++c)
            src[(size_t)i*step+c] = (uint8_t)((i*79 + c*53 + (i>>3)*17 + width*13) ^ (i*7+c));
    uint8_t *original = malloc(room), *expected = malloc(room);
    assert(original && expected);
    memcpy(original,source,room);
    memset(expected,fill,room);
    for (unsigned i=0;i<width;++i)
        memcpy(expected+(dst-target)+(width-1-i)*step,src+i*step,step);
    uint64_t written = sentinel;
    assert(vive_hflip_row(src,src_len,dst,dst_len,width,step,&written));
    assert(written == n && !memcmp(target,expected,room) && !memcmp(source,original,room));
    ++successes;
    if (width) {
        memset(target,fill,room);
        reject(src,n-1,dst,dst_len,width,step);
        reject(src,src_len,dst,n-1,width,step);
        for (size_t i=0;i<room;++i) assert(target[i]==fill);
        assert(!memcmp(source,original,room));
    }
    free(expected);
    free(original);
}

int main(void)
{
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *src = guarded(page), *dst = guarded(page);
    const unsigned large[] = {127,128,129,255,256,257,511,512,513,960,1919,1920,1921};
    for (unsigned step=1;step<=3;step+=2)
        for (unsigned v=0;v<4;++v) {
            for (unsigned w=0;w<=95;++w) row(src+page,dst+page,page*2,w,step,v);
            for (size_t i=0;i<sizeof(large)/sizeof(*large);++i) row(src+page,dst+page,page*2,large[i],step,v);
        }

    uint64_t out=sentinel, input[8], output[8], saved[8];
    memset(input,fill,sizeof(input)); memset(output,fill,sizeof(output)); memcpy(saved,input,sizeof(saved));
    uint8_t *a=(uint8_t *)input, *b=(uint8_t *)output;
    for (unsigned step=1;step<=3;step+=2) {
        assert(vive_hflip_row(NULL,0,NULL,0,0,step,&out) && out==0);
        ++successes;
        reject(a,32,a,32,4,step);
        reject(a,32,a+31,32,4,step);
        reject(a,32,a+31,32,0,step);
        reject(NULL,1,b,32,1,step);
        reject(a,32,NULL,1,1,step);
        reject(a,32,b,32,UINT64_MAX,step);
        assert(!vive_hflip_row(a,32,b,32,4,step,NULL));
        assert(!vive_hflip_row(a,32,b,32,4,step,input));
        assert(!vive_hflip_row(a,32,b,32,4,step,output));
        refusals+=3;
    }
    reject(a,32,b,32,UINT64_MAX/3+1,3);
    reject(a,32,b,32,4,(UINT64_C(1)<<32)|3);
    for (unsigned bad=0;bad<=4;bad+=2) {
        reject(a,32,b,32,0,bad);
        reject(a,32,b,32,8,bad);
    }
    assert(!memcmp(input,saved,sizeof(saved)) && !memcmp(output,saved,sizeof(saved)));
    assert(!munmap(src,4*page) && !munmap(dst,4*page));
    printf("%u checked reversals, %u untouched refusals\n",successes,refusals);
}
